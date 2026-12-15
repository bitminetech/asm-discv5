import ImportedProofs.Discv5ENRDecode.RISCV64.FieldOps

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


set_option linter.unusedSimpArgs false

theorem ready990 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 990#64) :
    Executed linked s .at990 (Block.at990.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values990 (linked : LinkedImage) (s : CPU) :
    let t := Block.at990.out linked s
    t.pc = (if Branch.taken .ne (s.reg 10#5) 0#64 then s.pc + 14#64 else s.pc + 2#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept990 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at990.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]

theorem trace990 (linked : LinkedImage) (s : CPU) :
    Block.at990.trace linked s =
      fetchGranules s.pc 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready992 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 992#64)
    (g0 : (Access.read ((s.reg 18#5) + 472#64) .double).permitted s.mem = true) :
    Executed linked s .at992 (Block.at992.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using g0

theorem values992 (linked : LinkedImage) (s : CPU) :
    let t := Block.at992.out linked s
    t.pc = (if Branch.taken .eq (s.mem.read64 ((s.reg 18#5) + 472#64)) 0#64 then s.pc + 12#64 else s.pc + 8#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 ((s.reg 18#5) + 472#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept992 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) :
    (Block.at992.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5]

theorem trace992 (linked : LinkedImage) (s : CPU) :
    Block.at992.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 18#5) + 472#64) .double]) ++
      fetchGranules (s.pc + 4#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready1000 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 1000#64) :
    Executed linked s .at1000 (Block.at1000.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values1000 (linked : LinkedImage) (s : CPU) :
    let t := Block.at1000.out linked s
    t.pc = (s.pc + 6#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = 0#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept1000 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) :
    (Block.at1000.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10]

theorem trace1000 (linked : LinkedImage) (s : CPU) :
    Block.at1000.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready1004 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 1004#64) :
    Executed linked s .at1004 (Block.at1004.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values1004 (linked : LinkedImage) (s : CPU) :
    let t := Block.at1004.out linked s
    t.pc = (s.pc + 2#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = 4#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept1004 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) :
    (Block.at1004.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10]

theorem trace1004 (linked : LinkedImage) (s : CPU) :
    Block.at1004.trace linked s =
      fetchGranules s.pc 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
