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

theorem ready876 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 876#64)
    (g0 : (Access.read ((s.reg 2#5) + 120#64) .double).permitted s.mem = true)
    (g1 : (Access.read ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64) .double).permitted s.mem = true) :
    Executed linked s .at876 (Block.at876.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 g1)

theorem values876 (linked : LinkedImage) (s : CPU) :
    let t := Block.at876.out linked s
    t.pc = (s.pc + 18#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64)) ∧
    t.reg 10#5 = ((s.reg 18#5) + 8#64) ∧
    t.reg 11#5 = ((s.reg 20#5) + (s.mem.read64 ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64))) ∧
    t.reg 12#5 = 64#64 ∧
    t.reg 28#5 = (s.mem.read64 ((s.reg 2#5) + 120#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept876 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) (h28 : x ≠ 28#5) :
    (Block.at876.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h10, h11, h12, h28]

theorem trace876 (linked : LinkedImage) (s : CPU) :
    Block.at876.trace linked s =
      (fetchGranules s.pc 2 ++ [Access.read ((s.reg 2#5) + 120#64) .double]) ++
      (fetchGranules (s.pc + 2#64) 4 ++ [Access.read ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64) .double]) ++
      fetchGranules (s.pc + 6#64) 4 ++
      fetchGranules (s.pc + 10#64) 4 ++
      fetchGranules (s.pc + 14#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready898 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 898#64)
    (g0 : (Access.read ((s.reg 2#5) + 120#64) .double).permitted s.mem = true)
    (g1 : (Access.read ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64) .double).permitted s.mem = true)
    (g2 : (Access.read ((s.reg 21#5) + 8#64) .double).permitted s.mem = true)
    (g3 : (Access.read ((s.reg 21#5) + 16#64) .double).permitted s.mem = true) :
    Executed linked s .at898 (Block.at898.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 (And.intro g1 (And.intro g2 g3)))

theorem values898 (linked : LinkedImage) (s : CPU) :
    let t := Block.at898.out linked s
    t.pc = (s.pc + 36#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 ((s.reg 21#5) + 8#64)) ∧
    t.reg 6#5 = (s.mem.read64 ((s.reg 21#5) + 16#64)) ∧
    t.reg 10#5 = ((s.reg 18#5) + 72#64) ∧
    t.reg 11#5 = (((s.mem.read64 ((s.reg 21#5) + 8#64)) + (s.mem.read64 ((s.reg 21#5) + 16#64))) - ((s.mem.read64 ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64)) + 64#64)) ∧
    t.reg 12#5 = 192#64 ∧
    t.reg 23#5 = ((s.mem.read64 ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64)) + 64#64) ∧
    t.reg 24#5 = (((s.mem.read64 ((s.reg 21#5) + 8#64)) + (s.mem.read64 ((s.reg 21#5) + 16#64))) - ((s.mem.read64 ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64)) + 64#64)) ∧
    t.reg 28#5 = (s.mem.read64 ((s.reg 2#5) + 120#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept898 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h6 : x ≠ 6#5) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) (h23 : x ≠ 23#5) (h24 : x ≠ 24#5) (h28 : x ≠ 28#5) :
    (Block.at898.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h6, h10, h11, h12, h23, h24, h28]

theorem trace898 (linked : LinkedImage) (s : CPU) :
    Block.at898.trace linked s =
      (fetchGranules s.pc 2 ++ [Access.read ((s.reg 2#5) + 120#64) .double]) ++
      (fetchGranules (s.pc + 2#64) 4 ++ [Access.read ((s.mem.read64 ((s.reg 2#5) + 120#64)) + 8#64) .double]) ++
      fetchGranules (s.pc + 6#64) 4 ++
      (fetchGranules (s.pc + 10#64) 4 ++ [Access.read ((s.reg 21#5) + 8#64) .double]) ++
      (fetchGranules (s.pc + 14#64) 4 ++ [Access.read ((s.reg 21#5) + 16#64) .double]) ++
      fetchGranules (s.pc + 18#64) 4 ++
      fetchGranules (s.pc + 22#64) 4 ++
      fetchGranules (s.pc + 26#64) 4 ++
      fetchGranules (s.pc + 30#64) 2 ++
      fetchGranules (s.pc + 32#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
