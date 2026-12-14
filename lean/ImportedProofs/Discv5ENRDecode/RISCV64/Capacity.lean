import ImportedProofs.Discv5ENRDecode.RISCV64.Save

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {s t : CPU}

def staged (linked : LinkedImage) (s : CPU) := Block.at28.out linked (saved s 13)

theorem stage (h : Resident linked (saved s 13)) (pc : s.pc = linkedAddress linked) :
    Executed linked (saved s 13) .at28 (staged linked s) := by
  apply execute_block _ h
  simp [Enabled, Block.code, scalar_aligned, scalar_data, scalar_step, Instruction.step, Op.accesses,
    saved_pc _ pc, BitVec.add_assoc]

theorem stage_shape (linked : LinkedImage) (s : CPU) :
    let a := staged linked s
    a.pc = s.pc + 36#64 ∧ a.reg 2 = frameBase s ∧ a.reg 9 = s.reg 10 ∧
    a.reg 18 = s.reg 11 ∧ a.reg 19 = s.reg 12 ∧ a.reg 10 = 1 ∧ a.mem = saveMemory s := by
  simp only [staged, Block.out, Block.code, runCode, scalar_step, Instruction.step, reg_put,
    reg_advance, memory_put, memory_advance, pc_put, pc_advance, saved, entered, pc_write, memory_write,
    reg_write, saveMemory]
  simp [BitVec.add_assoc]

def checked (linked : LinkedImage) (s : CPU) := Block.at36.out linked s

theorem check_size (h : Resident linked s) (pc : s.pc = linkedAddress linked + 36#64)
    (granted : (Access.read (s.reg 18) .double).permitted s.mem = true) :
    Executed linked s .at36 (checked linked s) := by
  apply execute_block _ h
  simp [Enabled, Block.code, scalar_aligned, scalar_data, scalar_step, Instruction.step, Op.accesses,
    pc, BitVec.add_assoc]
  exact granted

theorem checked_shape (linked : LinkedImage) (s : CPU) :
    let a := checked linked s
    a.pc = (if s.mem.read64 (s.reg 18) < 10240#64 then s.pc + 970#64 else s.pc + 12#64) ∧
    a.reg 2 = s.reg 2 ∧ a.reg 9 = s.reg 9 ∧ a.reg 18 = s.reg 18 ∧ a.reg 19 = s.reg 19 ∧
    a.reg 10 = s.reg 10 ∧ a.mem = s.mem := by
  simp (config := {decide := true}) [checked, Block.out, Block.code, runCode, scalar_step,
    Instruction.step, Branch.taken, BitVec.ult_eq_decide, Width.load, reg_put,
    BitVec.add_assoc]
  split
  next h =>
    simp [CPU.reg, CPU.put, CPU.advance]
    exact h
  next h =>
    simp [reg_put, BitVec.add_assoc]
    exact Nat.le_of_not_gt h

theorem stage_trace (linked : LinkedImage) (pc : s.pc = t.pc) :
    Block.at28.trace linked (saved s 13) = Block.at28.trace linked (saved t 13) := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_step, Instruction.step,
    Op.accesses, saved, entered, pc]

theorem check_trace (linked : LinkedImage) (pc : s.pc = t.pc) (scratch : s.reg 18 = t.reg 18) :
    Block.at36.trace linked s = Block.at36.trace linked t := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_step, Instruction.step,
    Op.accesses, pc]
  exact scratch

end Discv5.ENRDecode.RISCV64
