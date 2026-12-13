import ImportedProofs.Secp256k1Verify.X86_64.Reduce
import ImportedProofs.Secp256k1LiftX.ARM64.RootCheck

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1LiftX.ARM64 (difference difference_zero)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def loadAffineX : List Instr :=
  [loadWord .r8 .rsp 480 8, loadWord .r9 .rsp 488 8, loadWord .r10 .rsp 496 8, loadWord .r11 .rsp 504 8]

def xorSlot (dst : GPR) (off : Val) : Instr :=
  ⟨.bin .xor .q (.reg dst) (.mem (fromReg .rsp off)), 8⟩

def join (dst src : GPR) : Instr := ⟨.bin .or .q (.reg dst) (.reg src), 3⟩

def comparePoint : List Instr :=
  [xorSlot .r8 544, xorSlot .r9 552, xorSlot .r10 560, xorSlot .r11 568,
   join .r8 .r9, join .r10 .r11, join .r8 .r10]

def setResult : Instr := ⟨.setcc .e (.reg .rbp), 4⟩

theorem decision_sites :
    checkPath 0x3db loadAffineX = true ∧ checkPath 0x426 comparePoint = true ∧
    checkFlagPath 0x44f [setResult] = true := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem affine_x_effect (s : Cpu) (live : s.ms = none) :
    let t := execute loadAffineX s
    words t = readLimbs s.mem (s.regs.get .rsp + 480#64) ∧
      t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
      t.regs.get .rbp = s.regs.get .rbp ∧ t.rip = s.rip + 32#64 ∧ t.ms = none := by
  simp (config := {decide := true}) [loadAffineX, execute, load_word_effect, live, words, readLimbs,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem xor_slot (s : Cpu) (dst : GPR) (off : Val) (live : s.ms = none) :
    step (xorSlot dst off) s =
      let value := s.regs.get dst ^^^ s.mem.readSize .q (s.regs.get .rsp + off)
      {s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value s.oracle.draw.1 s.flags
        oracle := s.oracle.draw.2
        rip := s.rip + 8#64} := by
  rw [xorSlot, step_xor_reg_op .q dst false (.mem (fromReg .rsp off)) live rfl]
  simp [Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg, Value.trunc_q, Value.writeView_q]
  rfl

theorem join_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (join dst src) s =
      let v := s.regs.get dst ||| s.regs.get src
      {s with
        regs := s.regs.set dst v
        flags := Flags.logic .q v s.oracle.draw.1 s.flags
        oracle := s.oracle.draw.2
        rip := s.rip + 3#64} := by
  rw [join, step_or_reg_op .q dst false (.reg src) live rfl]
  simp [Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q]
  rfl

noncomputable section
local instance (a b : Words) : Decidable (a = b) := Classical.propDecidable _

structure ComparedPoint (s t : Cpu) : Prop where
  equal : t.flags.zf = decide (words s = readLimbs s.mem (s.regs.get .rsp + 544#64))
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  result : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 41#64
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem compare_point (s : Cpu) (live : s.ms = none) : ComparedPoint s (execute comparePoint s) := by
  constructor <;>
    simp (config := {decide := true}) [comparePoint, execute, xor_slot, join_effect, live, Regs.get_set_same,
      Regs.get_set_ne, BitVec.add_assoc]
  apply Bool.eq_iff_iff.mpr
  simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, words, readLimbs,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.add_assoc, BitVec.reduceAdd, and_assoc]

set_option linter.unusedSimpArgs false in
theorem set_result (s : Cpu) (live : s.ms = none) (old : s.regs.get .rbp = 0#64) :
    let t := step setResult s
    t.regs.get .rbp = (if s.flags.zf then 1#64 else 0#64) ∧
      t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.ms = none := by
  rw [setResult, step_setcc_reg .e .rbp live]
  cases h : s.flags.zf <;> simp [Cpu.setReg, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Cc.eval,
    h, old, Value.writeView, Value.trunc, Size.mask, live]

end

end Discv5.Imported.Secp256k1Verify.X86_64
