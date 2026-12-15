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
set_option maxHeartbeats 400000

theorem ready512 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 512#64) :
    Executed linked s .at512 (Block.at512.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values512 (linked : LinkedImage) (s : CPU) :
    let t := Block.at512.out linked s
    t.pc = (s.pc + 8#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = ((s.reg 19#5) + 80#64) ∧
    t.reg 11#5 = (s.reg 6#5) ∧
    t.reg 12#5 = 4#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept512 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) :
    (Block.at512.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10, h11, h12]

theorem trace512 (linked : LinkedImage) (s : CPU) :
    Block.at512.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 ++
      fetchGranules (s.pc + 6#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready524 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 524#64)
    (g0 : (Access.read ((s.reg 19#5) + 120#64) .double).permitted s.mem = true)
    (g1 : (Access.write ((s.reg 19#5) + 120#64) .double).permitted s.mem = true) :
    Executed linked s .at524 (Block.at524.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 g1)

theorem values524 (linked : LinkedImage) (s : CPU) :
    let t := Block.at524.out linked s
    t.pc = (s.pc + 290#64) ∧
    t.mem = (s.mem.write64 ((s.reg 19#5) + 120#64) ((s.mem.read64 ((s.reg 19#5) + 120#64)) ||| 1#64)) ∧
    t.reg 13#5 = ((s.mem.read64 ((s.reg 19#5) + 120#64)) ||| 1#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept524 (linked : LinkedImage) (s : CPU) (x : Reg) (h13 : x ≠ 13#5) :
    (Block.at524.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h13]

theorem trace524 (linked : LinkedImage) (s : CPU) :
    Block.at524.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 4#64) 4 ++
      (fetchGranules (s.pc + 8#64) 4 ++ [Access.write ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 12#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready602 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 602#64)
    (g0 : (Access.write ((s.reg 19#5) + 88#64) .double).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 19#5) + 120#64) .double).permitted (s.mem.write64 ((s.reg 19#5) + 88#64) (s.reg 10#5)) = true)
    (g2 : (Access.write ((s.reg 19#5) + 120#64) .double).permitted (s.mem.write64 ((s.reg 19#5) + 88#64) (s.reg 10#5)) = true) :
    Executed linked s .at602 (Block.at602.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 (And.intro g1 g2))

theorem values602 (linked : LinkedImage) (s : CPU) :
    let t := Block.at602.out linked s
    t.pc = (s.pc + 212#64) ∧
    t.mem = ((s.mem.write64 ((s.reg 19#5) + 88#64) (s.reg 10#5)).write64 ((s.reg 19#5) + 120#64) (((s.mem.write64 ((s.reg 19#5) + 88#64) (s.reg 10#5)).read64 ((s.reg 19#5) + 120#64)) ||| 2#64)) ∧
    t.reg 13#5 = (((s.mem.write64 ((s.reg 19#5) + 88#64) (s.reg 10#5)).read64 ((s.reg 19#5) + 120#64)) ||| 2#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept602 (linked : LinkedImage) (s : CPU) (x : Reg) (h13 : x ≠ 13#5) :
    (Block.at602.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h13]

theorem trace602 (linked : LinkedImage) (s : CPU) :
    Block.at602.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.write ((s.reg 19#5) + 88#64) .double]) ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 8#64) 4 ++
      (fetchGranules (s.pc + 12#64) 4 ++ [Access.write ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 16#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready634 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 634#64) :
    Executed linked s .at634 (Block.at634.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values634 (linked : LinkedImage) (s : CPU) :
    let t := Block.at634.out linked s
    t.pc = (s.pc + 8#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = ((s.reg 19#5) + 96#64) ∧
    t.reg 11#5 = (s.reg 6#5) ∧
    t.reg 12#5 = 16#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept634 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) (h12 : x ≠ 12#5) :
    (Block.at634.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10, h11, h12]

theorem trace634 (linked : LinkedImage) (s : CPU) :
    Block.at634.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 ++
      fetchGranules (s.pc + 6#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready646 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 646#64)
    (g0 : (Access.read ((s.reg 19#5) + 120#64) .double).permitted s.mem = true)
    (g1 : (Access.write ((s.reg 19#5) + 120#64) .double).permitted s.mem = true) :
    Executed linked s .at646 (Block.at646.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 g1)

theorem values646 (linked : LinkedImage) (s : CPU) :
    let t := Block.at646.out linked s
    t.pc = (s.pc + 168#64) ∧
    t.mem = (s.mem.write64 ((s.reg 19#5) + 120#64) ((s.mem.read64 ((s.reg 19#5) + 120#64)) ||| 4#64)) ∧
    t.reg 13#5 = ((s.mem.read64 ((s.reg 19#5) + 120#64)) ||| 4#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept646 (linked : LinkedImage) (s : CPU) (x : Reg) (h13 : x ≠ 13#5) :
    (Block.at646.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h13]

theorem trace646 (linked : LinkedImage) (s : CPU) :
    Block.at646.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 4#64) 4 ++
      (fetchGranules (s.pc + 8#64) 4 ++ [Access.write ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 12#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready734 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 734#64)
    (g0 : (Access.write ((s.reg 19#5) + 112#64) .double).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 19#5) + 120#64) .double).permitted (s.mem.write64 ((s.reg 19#5) + 112#64) (s.reg 10#5)) = true)
    (g2 : (Access.write ((s.reg 19#5) + 120#64) .double).permitted (s.mem.write64 ((s.reg 19#5) + 112#64) (s.reg 10#5)) = true) :
    Executed linked s .at734 (Block.at734.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 (And.intro g1 g2))

theorem values734 (linked : LinkedImage) (s : CPU) :
    let t := Block.at734.out linked s
    t.pc = (s.pc + 80#64) ∧
    t.mem = ((s.mem.write64 ((s.reg 19#5) + 112#64) (s.reg 10#5)).write64 ((s.reg 19#5) + 120#64) (((s.mem.write64 ((s.reg 19#5) + 112#64) (s.reg 10#5)).read64 ((s.reg 19#5) + 120#64)) ||| 8#64)) ∧
    t.reg 13#5 = (((s.mem.write64 ((s.reg 19#5) + 112#64) (s.reg 10#5)).read64 ((s.reg 19#5) + 120#64)) ||| 8#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept734 (linked : LinkedImage) (s : CPU) (x : Reg) (h13 : x ≠ 13#5) :
    (Block.at734.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h13]

theorem trace734 (linked : LinkedImage) (s : CPU) :
    Block.at734.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.write ((s.reg 19#5) + 112#64) .double]) ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 8#64) 4 ++
      (fetchGranules (s.pc + 12#64) 4 ++ [Access.write ((s.reg 19#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 16#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
