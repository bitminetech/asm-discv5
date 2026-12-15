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

theorem ready814 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 814#64)
    (g0 : (Access.read (((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) + 24#64) .double).permitted s.mem = true) :
    Executed linked s .at814 (Block.at814.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa [BitVec.add_assoc] using g0

private def advanceCode (d : Addr) : Code :=
    [(814, .scalar 2 (.addi 25 25 1)),
     (816, .scalar 4 (.addi 29 23 1)),
     (820, .scalar 4 (.slli 28 29 5)),
     (824, .scalar 2 (.add 28 28 21)),
     (826, .scalar 4 (.load .double 5 28 24)),
     (830, .scalar 4 (.add 23 29 5)),
     (834, .scalar 2 (.jump d))]

private theorem values814_aux (d : Addr) (s : CPU) :
    let t := runCode s (advanceCode d)
    t.pc = (s.pc + 20#64 + d) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 (((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) + 24#64)) ∧
    t.reg 23#5 = (((s.reg 23#5) + 1#64) + (s.mem.read64 (((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) + 24#64))) ∧
    t.reg 25#5 = ((s.reg 25#5) + 1#64) ∧
    t.reg 28#5 = ((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) ∧
    t.reg 29#5 = ((s.reg 23#5) + 1#64) := by
  simp only [advanceCode, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values814 (linked : LinkedImage) (s : CPU) :
    let t := Block.at814.out linked s
    t.pc = (s.pc + 20#64 + (-600#64)) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 (((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) + 24#64)) ∧
    t.reg 23#5 = (((s.reg 23#5) + 1#64) + (s.mem.read64 (((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) + 24#64))) ∧
    t.reg 25#5 = ((s.reg 25#5) + 1#64) ∧
    t.reg 28#5 = ((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) ∧
    t.reg 29#5 = ((s.reg 23#5) + 1#64) :=
  values814_aux (-600#64) s

private theorem kept814_aux (d : Addr) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h23 : x ≠ 23#5) (h25 : x ≠ 25#5) (h28 : x ≠ 28#5) (h29 : x ≠ 29#5) :
    (runCode s (advanceCode d)).reg x = s.reg x := by
  simp only [advanceCode, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h23, h25, h28, h29]

theorem kept814 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h23 : x ≠ 23#5) (h25 : x ≠ 25#5) (h28 : x ≠ 28#5) (h29 : x ≠ 29#5) :
    (Block.at814.out linked s).reg x = s.reg x :=
  kept814_aux (-600#64) s x h5 h23 h25 h28 h29

theorem trace814 (linked : LinkedImage) (s : CPU) :
    Block.at814.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 4 ++
      fetchGranules (s.pc + 6#64) 4 ++
      fetchGranules (s.pc + 10#64) 2 ++
      (fetchGranules (s.pc + 12#64) 4 ++ [Access.read (((((s.reg 23#5) + 1#64) <<< 5) + (s.reg 21#5)) + 24#64) .double]) ++
      fetchGranules (s.pc + 16#64) 4 ++
      fetchGranules (s.pc + 20#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready836 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 836#64) :
    Executed linked s .at836 (Block.at836.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values836 (linked : LinkedImage) (s : CPU) :
    let t := Block.at836.out linked s
    t.pc = (if Branch.taken .ne (s.reg 26#5) 3#64 then s.pc + 168#64 else s.pc + 6#64) ∧
    t.mem = s.mem ∧
    t.reg 17#5 = 3#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept836 (linked : LinkedImage) (s : CPU) (x : Reg) (h17 : x ≠ 17#5) :
    (Block.at836.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h17]

theorem trace836 (linked : LinkedImage) (s : CPU) :
    Block.at836.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
