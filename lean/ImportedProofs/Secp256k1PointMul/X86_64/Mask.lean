import ImportedProofs.Secp256k1PointMul.X86_64.Control

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)
open Crypto.Poly1305.X86_64 (execute_append)

def limbAddress (s : Cpu) (index : Fin 256) : Val :=
  s.regs.get .rbp + BitVec.ofNat 64 (8 * (index.val / 64))

def maskPrefix : List Instr := maskCode.take 4
def maskSuffix : List Instr := maskCode.drop 4

private theorem index_data (i : Fin 256) :
    Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val ∧
    ((BitVec.ofNat 64 i.val >>> 6) * 8#64) = BitVec.ofNat 64 (8 * (i.val / 64)) ∧
    (BitVec.ofNat 64 i.val).toNat = i.val :=
  (by decide +kernel : ∀ i : Fin 256,
    Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val ∧
    ((BitVec.ofNat 64 i.val >>> 6) * 8#64) = BitVec.ofNat 64 (8 * (i.val / 64)) ∧
    (BitVec.ofNat 64 i.val).toNat = i.val) i

private theorem prefix_effect (s : Cpu) (index : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 index.val) :
    let out := execute maskPrefix s
    out.regs.get .rax = s.mem.readSize .q (limbAddress s index) ∧
      out.regs.get .rcx = s.regs.get .r12 ∧ out.rip = s.rip + 15#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r) := by
  simp only [maskPrefix, maskCode, List.take_succ_cons, List.take_zero,
    execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_reg .q .rax .r12 live,
    step_shift_reg_nonzero .shr .q .rax _ (by exact live) (by decide),
    step_mov_reg_mem .q .rax _ (by exact live) rfl,
    step_mov_reg_reg .d .rcx .r12 (by exact live)]
  have full (w : Val) : w &&& 0xffffffffffffffff#64 = w := BitVec.and_allOnes
  obtain ⟨narrow, bytes, _⟩ := index_data index
  simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, full,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_ne, BitVec.add_assoc, Flags.shiftCount,
    limbAddress, counter, bytes, live]
  have asMask : BitVec.ofNat 64 index.val &&& 0xffffffff#64 = BitVec.ofNat 64 index.val := narrow
  refine ⟨by rw [asMask, asMask], ?_⟩
  intro r a c
  rw [Regs.get_set_ne _ _ _ _ (fun eq => c eq.symm), Regs.get_set_ne _ _ _ _ (fun eq => a eq.symm)]

private theorem shift_keeps (s : Cpu) (live : s.ms = none) :
    ∀ r, r ≠ .rax → (step shiftByCL s).regs.get r = s.regs.get r := by
  intro r neq
  by_cases zero : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = 0 <;>
    simp [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Regs.get_set_ne _ _ _ _ neq.symm]

private theorem reduce_bit (v : Val) :
    v &&& 0xffffffff#64 &&& 1#64 &&& 0xffffffff#64 &&& 0xffffffff#64 =
      if v.getLsbD 0 then 1#64 else 0#64 := by
  rw [show v &&& 0xffffffff#64 &&& 1#64 &&& 0xffffffff#64 &&& 0xffffffff#64 =
      v &&& (0xffffffff#64 &&& (1#64 &&& (0xffffffff#64 &&& 0xffffffff#64))) by
      simp only [BitVec.and_assoc]]
  rw [show 0xffffffff#64 &&& (1#64 &&& (0xffffffff#64 &&& 0xffffffff#64)) = 1#64 by
    decide +kernel, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases v.getLsbD 0 <;> decide +kernel

private theorem suffix_tail_effect (s : Cpu) (live : s.ms = none) :
    let out := execute (maskSuffix.drop 1) s
    out.regs.get .rax = (if (s.regs.get .rax).getLsbD 0 then -1#64 else 0#64) ∧
      out.regs.get .rcx = 0#64 ∧ out.rip = s.rip + 8#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r) := by
  simp only [maskSuffix, maskCode, List.drop_succ_cons, List.drop_zero, execute, List.foldl_cons, List.foldl_nil]
  rw [step_and_reg_op .d .rax false (.imm 1) live rfl]
  have full (w : Val) : w &&& 0xffffffffffffffff#64 = w := BitVec.and_allOnes
  simp (config := {decide := true}) [negMask, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView, Size.mask, full, Flags.subResult,
    BitVec.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [reduce_bit]
    change (-(if (s.regs.get .rax).getLsbD 0 then 1#64 else 0#64)) =
      (if (s.regs.get .rax).getLsbD 0 then -1#64 else 0#64)
    cases (s.regs.get .rax).getLsbD 0 <;> rfl
  · intro r a c
    rw [Regs.get_set_ne _ _ _ _ (fun eq => c eq.symm), Regs.get_set_ne _ _ _ _ (fun eq => a eq.symm)]

structure Masked (s out : Cpu) (bit : Bool) : Prop where
  mask : out.regs.get .rax = if bit then -1#64 else 0#64
  index : out.regs.get .rcx = 0#64
  pc : out.rip = s.rip + 26#64
  memory : out.mem = s.mem
  live : out.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r

theorem mask_effect (s : Cpu) (index : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 index.val) (value : Nat)
    (limb : s.mem.readSize .q (limbAddress s index) = scalarLimb value (index.val / 64)) :
    Masked s (execute maskCode s) (value.testBit index.val) := by
  let front := execute maskPrefix s
  let shifted := step shiftByCL front
  obtain ⟨word, rcx, frontPC, frontMem, frontLive, frontKeep⟩ := prefix_effect s index live counter
  obtain ⟨bits, shiftPC, shiftLive, shiftMem⟩ := shift_data front frontLive
  obtain ⟨rax, count, tailPC, tailMem, tailLive, tailKeep⟩ := suffix_tail_effect shifted shiftLive
  have compared : (shifted.regs.get .rax).getLsbD 0 = value.testBit index.val := by
    rw [show shifted.regs.get .rax = _ from bits, show front.regs.get .rax = _ from word,
      show front.regs.get .rcx = _ from rcx, counter, limb, (index_data index).2.2,
      BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact loaded_scalar_bit value index
  have path : execute maskCode s = execute (maskSuffix.drop 1) shifted := by
    rw [show maskCode = maskPrefix ++ maskSuffix by rfl, execute_append]
    rfl
  rw [path]
  refine ⟨compared ▸ rax, count, ?_, tailMem.trans (shiftMem.trans frontMem), tailLive, ?_⟩
  · rw [tailPC, show shifted.rip = _ from shiftPC, show front.rip = _ from frontPC, BitVec.add_assoc,
      BitVec.add_assoc]
    rfl
  · intro r a c
    exact (tailKeep r a c).trans ((shift_keeps front frontLive r a).trans (frontKeep r a c))

end Discv5.Imported.Secp256k1PointMul.X86_64
