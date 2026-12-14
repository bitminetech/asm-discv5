import ImportedProofs.Discv5ENRDecode.RISCV64.Cleared

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {s t : CPU} {linked : LinkedImage}

theorem branch_pc (s : CPU) (b : Branch) (x y : Reg) (d : Addr) (w : Nat) :
    ((⟨.branch b x y d, w⟩ : Instruction).step s).pc =
      if b.taken (s.reg x) (s.reg y) then s.pc + d else s.pc + BitVec.ofNat 64 w := by
  simp only [Instruction.step]
  split <;> rfl

theorem branch_reg (s : CPU) (b : Branch) (x y : Reg) (d : Addr) (w : Nat) (r : Reg) :
    ((⟨.branch b x y d, w⟩ : Instruction).step s).reg r = s.reg r := by
  simp only [Instruction.step]
  split <;> rfl

theorem branch_mem (s : CPU) (b : Branch) (x y : Reg) (d : Addr) (w : Nat) :
    ((⟨.branch b x y d, w⟩ : Instruction).step s).mem = s.mem := by
  simp only [Instruction.step]
  split <;> rfl

def lengthWord (s : CPU) := s.mem.read64 (s.reg 9 + 16#64)

theorem length_load (h : Resident linked s) (pc : s.pc = linkedAddress linked + 60#64)
    (read : (Access.read (s.reg 9 + 16#64) .double).permitted s.mem = true) :
    Executed linked s .at60 (Block.at60.out linked s) := by
  apply execute_block _ h
  simp [Enabled, Block.code, scalar_aligned, scalar_data, scalar_step, Instruction.step,
    Op.accesses, pc, BitVec.add_assoc]
  exact read

theorem nat_zero (v : Addr) : v.toNat = 0 ↔ v = 0#64 :=
  ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => h ▸ rfl⟩

theorem length_load_shape (linked : LinkedImage) (s : CPU) :
    let a := Block.at60.out linked s
    a.pc = (if (lengthWord s).toNat = 0 then s.pc + 944#64 else s.pc + 8#64) ∧
    a.reg 5 = lengthWord s ∧ a.reg 2 = s.reg 2 ∧ a.reg 9 = s.reg 9 ∧ a.reg 18 = s.reg 18 ∧
    a.reg 19 = s.reg 19 ∧ a.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_reg, branch_mem]
  simp (config := {decide := true}) [Instruction.step, Width.load, Branch.taken, reg_put,
    BitVec.add_assoc, lengthWord, nat_zero]

theorem length_limit (h : Resident linked s) (pc : s.pc = linkedAddress linked + 68#64) :
    Executed linked s .at68 (Block.at68.out linked s) := by
  apply execute_block _ h
  simp [Enabled, Block.code, scalar_aligned, scalar_data, scalar_step, Instruction.step,
    Op.accesses, pc, BitVec.add_assoc]

theorem length_limit_shape (linked : LinkedImage) (s : CPU) :
    let a := Block.at68.out linked s
    a.pc = (if 300 < (s.reg 5).toNat then s.pc + 936#64 else s.pc + 8#64) ∧
    a.reg 2 = s.reg 2 ∧ a.reg 9 = s.reg 9 ∧ a.reg 18 = s.reg 18 ∧
    a.reg 19 = s.reg 19 ∧ a.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_reg, branch_mem]
  simp (config := {decide := true}) [Instruction.step, Branch.taken, reg_put,
    BitVec.add_assoc, BitVec.ult_eq_decide]
  rfl

theorem length_load_trace (linked : LinkedImage) (pc : s.pc = t.pc) (input : s.reg 9 = t.reg 9) :
    Block.at60.trace linked s = Block.at60.trace linked t := by
  simp [Block.trace, Block.code, codeEvents, scalar_step, Instruction.step, scalar_data,
    Op.accesses, pc]
  exact input

theorem length_limit_trace (linked : LinkedImage) (pc : s.pc = t.pc) :
    Block.at68.trace linked s = Block.at68.trace linked t := by
  simp [Block.trace, Block.code, codeEvents, scalar_step, Instruction.step, scalar_data,
    Op.accesses, pc]

end Discv5.ENRDecode.RISCV64
