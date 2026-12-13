import ImportedProofs.Secp256k1LiftX.RISCV64.Code
import Proofs.P256ModPow.RISCVControl

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModPow.RISCV64 (decodeChunk run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

private def tagPrefix : List Op :=
  [scalar (.load .byte 19 18 0) 4, scalar (.addi 5 19 (-2#64)) 4,
   scalar (.addi 6 0 1) 2]

private def tagBranch : Op := scalar (.branch .ltu 6 5 0x274#64) 4

def tagCode : List Op := tagPrefix ++ [tagBranch]

theorem tag_code_matches : ((instructions.drop 19).take 4).mapM decodeChunk = some tagCode := by
  decide +kernel

abbrev recognizedTag (tag : BitVec 8) : Prop := tag = 2#8 ∨ tag = 3#8

private theorem tag_range (tag : BitVec 8) :
    (1#64 < (tag.zeroExtend 64 - 2#64)) ↔ ¬ recognizedTag tag := by
  unfold recognizedTag
  bv_omega

private theorem branch_state (s : CPU) : tagBranch.step s =
    if (s.reg 6).ult (s.reg 5) then {s with pc := s.pc + 0x274#64} else s.advance 4 := rfl

private theorem tag_prefix_registers (s : CPU) :
    let pre := run tagPrefix s
    pre.reg 19 = (s.mem.read8 (s.reg 18)).zeroExtend 64 ∧
    pre.reg 5 = (s.mem.read8 (s.reg 18)).zeroExtend 64 - 2#64 ∧
    pre.reg 6 = 1#64 ∧ pre.reg 10 = s.reg 10 ∧ pre.reg 2 = s.reg 2 := by
  simp (config := {decide := true}) [tagPrefix, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
  rw [BitVec.sub_eq_add_neg, show -(2#64) = 18446744073709551614#64 by decide +kernel]

private theorem tag_prefix_pc (s : CPU) : (run tagPrefix s).pc = s.pc + 10#64 := by
  simp [tagPrefix, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

private theorem tag_prefix_mem (s : CPU) : (run tagPrefix s).mem = s.mem := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem tag_dispatch (s : CPU) :
    (run tagCode s).pc = s.pc + (if recognizedTag (s.mem.read8 (s.reg 18)) then 14#64 else 0x27e#64) ∧
    (run tagCode s).reg 19 = (s.mem.read8 (s.reg 18)).zeroExtend 64 ∧
    (run tagCode s).reg 10 = s.reg 10 ∧
    (run tagCode s).reg 2 = s.reg 2 ∧
    (run tagCode s).mem = s.mem := by
  have registers := tag_prefix_registers s
  have pc := tag_prefix_pc s
  have mem := tag_prefix_mem s
  have tested : run tagCode s = tagBranch.step (run tagPrefix s) := by
    simp [tagCode, run]
  generalize run tagPrefix s = pre at registers pc mem tested
  obtain ⟨savedTag, delta, one, output, sp⟩ := registers
  rw [tested, branch_state, one, delta]
  simp only [BitVec.ult, decide_eq_true_eq]
  have check : (1#64).toNat < ((s.mem.read8 (s.reg 18)).zeroExtend 64 - 2#64).toNat ↔
      ¬ recognizedTag (s.mem.read8 (s.reg 18)) := tag_range _
  by_cases recognized : recognizedTag (s.mem.read8 (s.reg 18))
  · have fallthrough : ¬ (1#64).toNat < ((s.mem.read8 (s.reg 18)).zeroExtend 64 - 2#64).toNat :=
      fun h => check.mp h recognized
    simp only [if_neg fallthrough, if_pos recognized]
    refine ⟨?_, savedTag, output, sp, mem⟩
    change pre.pc + 4#64 = s.pc + 14#64
    rw [pc, BitVec.add_assoc]
    rfl
  · have taken := check.mpr recognized
    simp only [if_pos taken, if_neg recognized]
    refine ⟨?_, savedTag, output, sp, mem⟩
    change pre.pc + 0x274#64 = s.pc + 0x27e#64
    rw [pc, BitVec.add_assoc]
    rfl

set_option maxRecDepth 12000 in
theorem tag_preserves (s : CPU) (r : Crypto.RISCV64.Reg)
    (temporary : r ≠ 5#5) (limit : r ≠ 6#5) (savedTag : r ≠ 19#5) :
    (run tagCode s).reg r = s.reg r := by
  have preserved : (run tagPrefix s).reg r = s.reg r := by
    simp [tagPrefix, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      temporary, limit, savedTag]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero s).symm
    · rfl
  change (tagBranch.step (run tagPrefix s)).reg r = _
  generalize run tagPrefix s = pre at preserved ⊢
  rw [branch_state]
  split <;> exact preserved

end Discv5.Imported.Secp256k1LiftX.RISCV64
