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

theorem ready938 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 938#64) :
    Executed linked s .at938 (Block.at938.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values938 (linked : LinkedImage) (s : CPU) :
    let t := Block.at938.out linked s
    t.pc = (s.pc + 6#64) ∧
    t.mem = s.mem ∧
    t.reg 11#5 = ((s.reg 20#5) + (s.reg 23#5)) ∧
    t.reg 12#5 = (s.reg 24#5) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept938 (linked : LinkedImage) (s : CPU) (x : Reg) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) :
    (Block.at938.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h11, h12]

theorem trace938 (linked : LinkedImage) (s : CPU) :
    Block.at938.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready948 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 948#64) :
    Executed linked s .at948 (Block.at948.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values948 (linked : LinkedImage) (s : CPU) :
    let t := Block.at948.out linked s
    t.pc = (s.pc + 18#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = ((s.reg 18#5) + 72#64) ∧
    t.reg 11#5 = ((s.reg 10#5) - ((s.reg 18#5) + 72#64)) ∧
    t.reg 12#5 = ((s.reg 18#5) + 440#64) ∧
    t.reg 13#5 = 1#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept948 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) (h13 : x ≠ 13#5) :
    (Block.at948.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10, h11, h12, h13]

theorem trace948 (linked : LinkedImage) (s : CPU) :
    Block.at948.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 4 ++
      fetchGranules (s.pc + 8#64) 4 ++
      fetchGranules (s.pc + 12#64) 4 ++
      fetchGranules (s.pc + 16#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready970 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 970#64) :
    Executed linked s .at970 (Block.at970.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values970 (linked : LinkedImage) (s : CPU) :
    let t := Block.at970.out linked s
    t.pc = (s.pc + 16#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = ((s.reg 19#5) + 32#64) ∧
    t.reg 11#5 = ((s.reg 18#5) + 440#64) ∧
    t.reg 12#5 = ((s.reg 18#5) + 8#64) ∧
    t.reg 13#5 = ((s.reg 18#5) + 472#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept970 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) (h13 : x ≠ 13#5) :
    (Block.at970.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10, h11, h12, h13]

theorem trace970 (linked : LinkedImage) (s : CPU) :
    Block.at970.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 4 ++
      fetchGranules (s.pc + 8#64) 4 ++
      fetchGranules (s.pc + 12#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
