import ImportedProofs.Secp256k1PointDouble.RISCV64.Stages
import ImportedProofs.Secp256k1PointDouble.Field
import Proofs.ModularAdd.RISCVEqual
import Proofs.ModularSub.RISCVEqual
import Proofs.P256ModMul.RISCVEqual

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Reg Memory)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModMul.RISCV64 (Footprints stackRegion resultRegion leftRegion rightRegion constantRegion
  savedMemory initialLeft initialRight initialModulus initialInverse Inputs
  load_limbs_outside read_outside_stack restore_saved save_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def childInstructions : Operation → List (Array UInt8)
  | .add => Crypto.P256.ModAdd.RISCV64.instructions
  | .sub => Crypto.P256.ModSub.RISCV64.instructions
  | .mul => Crypto.P256.ModMul.RISCV64.instructions

def childCode : Operation → List Op
  | .add => Crypto.P256.ModAdd.RISCV64.code.map .core
  | .sub => Crypto.P256.ModSub.RISCV64.code.map .core
  | .mul => Crypto.P256.ModMul.RISCV64.program.map (fun op => .core (.core op))

def childSteps : Operation → Nat
  | .add => 65
  | .sub => 53
  | .mul => 395

set_option maxRecDepth 32768 in
theorem child_length (op : Operation) : (childCode op).length = childSteps op := by
  cases op <;> decide +kernel

def ValueAt (m : Memory) (p : Addr) : Nat := (readLimbs m p).value

structure FieldAccess (s : CPU) : Prop where
  footprints : Footprints s
  modulus : ValueAt s.mem (s.reg 13) = prime
  inverse : (s.mem.read64 (s.reg 13 + 32#64)).toNat = 0xd838091dd2253531
  left : ValueAt s.mem (s.reg 11) < prime
  right : ValueAt s.mem (s.reg 12) < prime

structure ChildEffect (op : Operation) (s out : CPU) : Prop where
  returns : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  stack : out.reg 2 = s.reg 2
  outputPointer : out.reg 9 = s.reg 9
  constantPointer : out.reg 26 = s.reg 26
  modulusPointer : out.reg 27 = s.reg 27
  value : ValueAt out.mem (s.reg 10) =
    op.residue (ValueAt s.mem (s.reg 11)) (ValueAt s.mem (s.reg 12))
  frame : ∀ p, ¬ (stackRegion s).Contains p → ¬ (resultRegion s).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem run_aes (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = Crypto.P256.ModAdd.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih (head.step s)

private theorem run_poly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (ops.map (fun op => Op.core (.core op))) s = Crypto.Poly1305.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih (head.step s)

private theorem read_result (m : Memory) (p : Addr) (w : Words) :
    ValueAt (writeLimbs m p w) p = w.value := by
  have stored (i : Nat) (hi : i < 4) :=
    writeWords_word m p (wordAt w) 4 i hi (by decide)
  have low : (writeLimbs m p w).read64 p = wordAt w 0 := by
    simpa only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] using stored 0 (by decide)
  unfold ValueAt readLimbs
  rw [low]
  change (Words.mk (wordAt w 0)
    ((Crypto.HMACSHA256.ARM64.writeWords m p (wordAt w) 4).read64 (p + BitVec.ofNat 64 (8 * 1)))
    ((Crypto.HMACSHA256.ARM64.writeWords m p (wordAt w) 4).read64 (p + BitVec.ofNat 64 (8 * 2)))
    ((Crypto.HMACSHA256.ARM64.writeWords m p (wordAt w) 4).read64 (p + BitVec.ofNat 64 (8 * 3)))).value = w.value
  rw [stored 1 (by decide), stored 2 (by decide), stored 3 (by decide)]
  cases w
  rfl

private theorem result_frame (s : CPU) (m : Memory) (w : Words) (valid : (resultRegion s).Valid)
    (p : Addr) (outside : ¬(resultRegion s).Contains p) :
    (writeLimbs m (s.reg 10) w).cells p = m.cells p := by
  exact writeWords_outside _ _ _ 4 _ (caller_outside_delta _ valid p outside)

private theorem preserves_aes (ops : List Crypto.AES128CTR.RISCV64.Op) (r : Reg)
    (check : ops.all (fun op => decide (op.registerTarget ≠ some r)) = true) (s : CPU) :
    (Crypto.P256.ModAdd.RISCV64.execute ops s).reg r = s.reg r :=
  Crypto.AES128CTR.RISCV64.run_keeps_register ops s r
    (fun op member => of_decide_eq_true (List.all_eq_true.mp check op member))

private theorem mul_register (s : CPU) (r : Reg)
    (check : Crypto.P256.ModMul.RISCV64.program.all
      (fun op => decide ((Crypto.AES128CTR.RISCV64.Op.core op).registerTarget ≠ some r)) = true) :
    (Crypto.Poly1305.RISCV64.execute Crypto.P256.ModMul.RISCV64.program s).reg r = s.reg r := by
  have h := preserves_aes (Crypto.P256.ModMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core)
    r (by simpa only [List.all_map, Function.comp_def] using check) s
  rw [← run_aes, List.map_map, Function.comp_def, run_poly] at h
  exact h

private theorem unbytes (w : Words) : ofLE (toLE 32 w.value) = w.value :=
  (ofLE_toLE _ _).trans (Nat.mod_eq_of_lt w.value_lt)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem child_effect (op : Operation) (s : CPU) (access : FieldAccess s) :
    ChildEffect op s (execute (childCode op) s) := by
  have left : (readLimbs s.mem (s.reg 11#5)).value < (readLimbs s.mem (s.reg 13#5)).value := by
    change ValueAt s.mem (s.reg 11) < ValueAt s.mem (s.reg 13)
    rw [access.modulus]
    exact access.left
  have right : (readLimbs s.mem (s.reg 12#5)).value < (readLimbs s.mem (s.reg 13#5)).value := by
    change ValueAt s.mem (s.reg 12) < ValueAt s.mem (s.reg 13)
    rw [access.modulus]
    exact access.right
  cases op
  · rw [childCode, run_aes]
    obtain ⟨memory, pc, stack⟩ := Crypto.P256.ModAdd.RISCV64.serial_effect s
    refine ⟨pc, stack, preserves_aes _ _ (by decide +kernel) s, preserves_aes _ _ (by decide +kernel) s,
      preserves_aes _ _ (by decide +kernel) s, ?_, ?_⟩
    · rw [memory]
      change ValueAt _ (s.reg 10#5) = _
      rw [read_result, Crypto.P256.ModAdd.selectLimbs_value _ _ _ left right]
      change (ValueAt s.mem (s.reg 11) + ValueAt s.mem (s.reg 12)) % ValueAt s.mem (s.reg 13) = _
      rw [access.modulus]
      rfl
    · intro p _ away
      rw [memory]
      exact result_frame _ _ _ access.footprints.result _ away
  · rw [childCode, run_aes]
    obtain ⟨memory, pc, stack⟩ := Crypto.P256.ModSub.RISCV64.serial_effect s
    refine ⟨pc, stack, preserves_aes _ _ (by decide +kernel) s, preserves_aes _ _ (by decide +kernel) s,
      preserves_aes _ _ (by decide +kernel) s, ?_, ?_⟩
    · rw [memory]
      change ValueAt _ (s.reg 10#5) = _
      rw [read_result, Crypto.P256.ModAdd.subtractResidues_value _ _ _ left right]
      change (ValueAt s.mem (s.reg 11) + ValueAt s.mem (s.reg 13) - ValueAt s.mem (s.reg 12)) %
        ValueAt s.mem (s.reg 13) = _
      rw [access.modulus]
      rfl
    · intro p _ away
      rw [memory]
      exact result_frame _ _ _ access.footprints.result _ away
  · rw [childCode, run_poly]
    have r := access.footprints
    have table : initialModulus s = prime :=
      (congrArg Words.value (load_limbs_outside s r.stack (constantRegion s) r.constants r.constantsSeparate
        (by decide : 32 ≤ 40))).trans access.modulus
    have inv : initialInverse s = 0xd838091dd2253531 :=
      (congrArg BitVec.toNat (read_outside_stack s r.stack (constantRegion s) r.constants r.constantsSeparate 32
        (by decide : 32 + 8 ≤ 40))).trans access.inverse
    have a : initialLeft s = ValueAt s.mem (s.reg 11) :=
      congrArg Words.value (load_limbs_outside s r.stack (leftRegion s) r.left r.leftSeparate
        (by decide : 32 ≤ 32))
    have b : initialRight s = ValueAt s.mem (s.reg 12) :=
      congrArg Words.value (load_limbs_outside s r.stack (rightRegion s) r.right r.rightSeparate
        (by decide : 32 ≤ 32))
    have args : Inputs s := by
      refine ⟨?_, ?_⟩
      · rw [table, inv]
        exact ⟨prime_positive, by decide +kernel⟩
      · rw [table, b]
        exact access.right
    obtain ⟨w, out⟩ := Crypto.P256.ModMul.RISCV64.computed_output s args
    refine ⟨out.pc, out.stack, restore_saved s _ w r out (9, 1) (by decide),
      mul_register _ _ (by decide +kernel), mul_register _ _ (by decide +kernel), ?_, ?_⟩
    · rw [out.memory, read_result]
      have decoded := congrArg ofLE out.functional
      change ofLE (toLE 32 w.value) = ofLE (Crypto.P256.ModMul.referenceBytes
        (toLE 32 (initialModulus s)) (toLE 32 (initialLeft s)) (toLE 32 (initialRight s))) at decoded
      rw [unbytes, Crypto.P256.ModMul.referenceBytes, table, a, b] at decoded
      have mBound : prime < 256 ^ 32 := by decide +kernel
      have lBound : ValueAt s.mem (s.reg 11) < 256 ^ 32 := (readLimbs _ _).value_lt
      have rBound : ValueAt s.mem (s.reg 12) < 256 ^ 32 := (readLimbs _ _).value_lt
      have resultBound := (residue_reduced .mul (ValueAt s.mem (s.reg 11)) (ValueAt s.mem (s.reg 12))).trans mBound
      change Crypto.P256.ModMul.referenceValue prime (ValueAt s.mem (s.reg 11))
        (ValueAt s.mem (s.reg 12)) < 256 ^ 32 at resultBound
      simpa only [ofLE_toLE, Operation.residue, Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt lBound, Nat.mod_eq_of_lt rBound,
        Nat.mod_eq_of_lt resultBound] using decoded
    · intro p outsideStack outsideResult
      rw [out.memory]
      exact (result_frame _ _ _ r.result p outsideResult).trans (save_outside s r.stack p outsideStack)

end Discv5.Imported.Secp256k1PointDouble.RISCV64
