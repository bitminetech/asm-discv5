import ImportedProofs.Secp256k1PointDouble.X86_64.Stages
import ImportedProofs.Secp256k1PointDouble.Field
import Proofs.ModularAdd.X86Equal
import Proofs.ModularSub.X86Equal
import Proofs.P256ModMul.X86Frame
import Proofs.P256ModPow.X86Memory

namespace Discv5.Imported.Secp256k1PointDouble.X86_64

open X86 Crypto.Baseline
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs read_stored)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg byteView byteView_read)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModPow.X86_64 (written_limbs written_outside)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

abbrev mulStack := Crypto.P256.ModMul.X86_64.stackRegion
abbrev resultRegion := Crypto.P256.ModAdd.X86_64.resultRegion

def childCode : Operation → List Instr
  | .add => Crypto.P256.ModAdd.X86_64.code
  | .sub => Crypto.P256.ModSub.X86_64.code
  | .mul => Crypto.P256.ModMul.X86_64.code

def childInstructions : Operation → List (Array UInt8)
  | .add => Crypto.P256.ModAdd.X86_64.instructions
  | .sub => Crypto.P256.ModSub.X86_64.instructions
  | .mul => Crypto.P256.ModMul.X86_64.instructions

def childSteps : Operation → Nat
  | .add => 28
  | .sub => 27
  | .mul => 288

set_option maxRecDepth 15000 in
theorem child_length (op : Operation) : (childCode op).length = childSteps op := by
  cases op <;> decide +kernel

def ValueAt (m : Mem) (p : Val) := (readLimbs m p).value

structure FieldAccess (s : Cpu) : Prop where
  live : s.ms = none
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackValid : (mulStack s).Valid
  resultValid : (resultRegion s).Valid
  stackResult : (mulStack s).Disjoint (resultRegion s)
  modulusSeparate : ∀ i : Fin 32, 32 ≤ (s.regs.get .rcx + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  returnSeparate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  modulus : ValueAt s.mem (s.regs.get .rcx) = prime
  inverse : Crypto.P256.ModMul.X86_64.initialInverse s = 0xd838091dd2253531
  mulModulus : Crypto.P256.ModMul.X86_64.initialModulus s = prime
  mulLeft : Crypto.P256.ModMul.X86_64.initialLeft s = ValueAt s.mem (s.regs.get .rsi)
  mulRight : Crypto.P256.ModMul.X86_64.initialRight s = ValueAt s.mem (s.regs.get .rdx)
  left : ValueAt s.mem (s.regs.get .rsi) < prime
  right : ValueAt s.mem (s.regs.get .rdx) < prime

structure ChildEffect (op : Operation) (s out : Cpu) : Prop where
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : ValueAt out.mem (s.regs.get .rdi) =
    op.residue (ValueAt s.mem (s.regs.get .rsi)) (ValueAt s.mem (s.regs.get .rdx))
  frame : ∀ p, ¬ (mulStack s).Contains p → ¬ (resultRegion s).Contains p →
    out.mem.read p = s.mem.read p

private theorem saved_outside_clobber (i : Fin 6) :
    savedReg i ∉ .rsp :: Crypto.P256.ModAdd.X86_64.coreClobbered := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp [savedReg, Crypto.P256.ModAdd.X86_64.coreClobbered]

private theorem written_result {s : Cpu} {m : Mem} (first last : Words)
    (h : byteView m = writeLimbs (writeLimbs (byteView s.mem) (s.regs.get .rdi) first)
      (s.regs.get .rdi) last) :
    readLimbs m (s.regs.get .rdi) = last := by
  let prior := Crypto.P256.ModMul.X86_64.writeLimbs s.mem (s.regs.get .rdi) first
  have same : byteView prior = writeLimbs (byteView s.mem) (s.regs.get .rdi) first :=
    Crypto.P256.ModMul.X86_64.write_bytes _ _ _
  exact read_stored ({s with mem := prior}) _ _ _ (by rw [h, show byteView prior = _ from same])

private theorem written_frame {s : Cpu} {m : Mem} (first last : Words)
    (h : byteView m = writeLimbs (writeLimbs (byteView s.mem) (s.regs.get .rdi) first)
      (s.regs.get .rdi) last)
    (valid : (resultRegion s).Valid) (p : Val) (outside : ¬ (resultRegion s).Contains p) :
    m.read p = s.mem.read p := by
  have gap := caller_outside_delta _ valid p outside
  change 32 ≤ (p - s.regs.get .rdi).toNat at gap
  have cells := congrArg (fun mem : Arm64.Memory => mem.cells p) h
  dsimp only at cells
  rw [writeLimbs, writeWords_outside _ _ _ _ _ gap, writeLimbs, writeWords_outside _ _ _ _ _ gap] at cells
  change some (none, m.read p) = some (none, s.mem.read p) at cells
  exact congrArg Prod.snd (Option.some.inj cells)

private theorem unbytes (w : Words) : ofLE (toLE 32 w.value) = w.value :=
  ofLE_toLE _ _ |>.trans (Nat.mod_eq_of_lt w.value_lt)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem child_effect (op : Operation) (s : Cpu) (grants : FieldAccess s) :
    ChildEffect op s (execute (childCode op) s) := by
  have modulus : (readLimbs s.mem (s.regs.get .rcx)).value = prime := grants.modulus
  have left : (readLimbs s.mem (s.regs.get .rsi)).value < (readLimbs s.mem (s.regs.get .rcx)).value := by
    rw [modulus]
    exact grants.left
  have right : (readLimbs s.mem (s.regs.get .rdx)).value < (readLimbs s.mem (s.regs.get .rcx)).value := by
    rw [modulus]
    exact grants.right
  cases op
  · obtain ⟨mem, live, exit, stack, saved⟩ :=
      Crypto.P256.ModAdd.X86_64.serial_effect s grants.live grants.modulusSeparate
        grants.returnSeparate grants.returnCanonical
    refine ⟨exit, live, stack, fun i => saved _ (saved_outside_clobber i), ?_,
      fun p _ hp => written_frame _ _ mem grants.resultValid p hp⟩
    unfold ValueAt childCode
    rw [written_result _ _ mem, Crypto.P256.ModAdd.selectLimbs_value _ _ _
      left right]
    rw [show (readLimbs s.mem (s.regs.get .rcx)).value = prime from grants.modulus]
    rfl
  · obtain ⟨mem, live, exit, stack, saved⟩ :=
      Crypto.P256.ModSub.X86_64.serial_effect s grants.live grants.modulusSeparate
        grants.returnSeparate grants.returnCanonical
    refine ⟨exit, live, stack, fun i => saved _ (saved_outside_clobber i), ?_,
      fun p _ hp => written_frame _ _ mem grants.resultValid p hp⟩
    unfold ValueAt childCode
    rw [written_result _ _ mem, Crypto.P256.ModAdd.subtractResidues_value _ _ _
      left right]
    rw [show (readLimbs s.mem (s.regs.get .rcx)).value = prime from grants.modulus]
    rfl
  · have inputs : Crypto.P256.ModMul.X86_64.InputValues s := by
      refine ⟨grants.live, ?_, ?_⟩
      · rw [grants.mulModulus, grants.inverse]
        exact ⟨prime_positive, by decide +kernel⟩
      · rw [grants.mulRight, grants.mulModulus]
        exact grants.right
    obtain ⟨w, result⟩ := Crypto.P256.ModMul.X86_64.native_result_with_frame
      s inputs grants.stackValid grants.resultValid grants.stackResult grants.returnCanonical
    refine ⟨result.returns, result.live, result.stack, result.saved, ?_, ?_⟩
    · unfold ValueAt childCode
      have same (m : Mem) (p : Val) : readLimbs m p = Crypto.P256.ModMul.X86_64.readLimbs m p := by
        simp [readLimbs, Crypto.P256.ModMul.X86_64.readLimbs, Crypto.X86_64.byteView_read64]
      rw [same, written_limbs _ _ result.memory]
      have decoded := congrArg ofLE result.value
      change ofLE (toLE 32 w.value) = ofLE
        (Crypto.P256.ModMul.referenceBytes (toLE 32 (Crypto.P256.ModMul.X86_64.initialModulus s))
          (toLE 32 (Crypto.P256.ModMul.X86_64.initialLeft s))
          (toLE 32 (Crypto.P256.ModMul.X86_64.initialRight s))) at decoded
      rw [unbytes, Crypto.P256.ModMul.referenceBytes, grants.mulModulus, grants.mulLeft, grants.mulRight] at decoded
      have mBound : prime < 256 ^ 32 := by decide +kernel
      have lBound : ValueAt s.mem (s.regs.get .rsi) < 256 ^ 32 := (readLimbs _ _).value_lt
      have rBound : ValueAt s.mem (s.regs.get .rdx) < 256 ^ 32 := (readLimbs _ _).value_lt
      have resultBound : Crypto.P256.ModMul.referenceValue prime
          (ValueAt s.mem (s.regs.get .rsi)) (ValueAt s.mem (s.regs.get .rdx)) < 256 ^ 32 :=
        (Crypto.P256.ModPow.X86_64.bound_reference _ _ _ prime_positive).trans mBound
      simpa only [ofLE_toLE, Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt lBound, Nat.mod_eq_of_lt rBound,
        Nat.mod_eq_of_lt resultBound] using decoded
    · intro p outsideStack outsideResult
      have gap : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat :=
        (by decide : 48 ≤ 56).trans (caller_outside_delta _ grants.stackValid p outsideStack)
      exact (written_outside _ grants.resultValid (by change 32 ≤ 32; decide) _ result.memory p outsideResult).trans
        (Crypto.P256.ModMul.X86_64.pushed_byte s p gap)

end Discv5.Imported.Secp256k1PointDouble.X86_64
