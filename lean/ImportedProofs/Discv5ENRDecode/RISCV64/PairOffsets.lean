import ImportedProofs.Discv5ENRDecode.RISCV64.PairOps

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
set_option maxHeartbeats 450000

theorem ready404 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 404#64)
    (g0 : (Access.write ((s.reg 16#5) + 8#64) .word).permitted s.mem = true)
    (g1 : (Access.write ((s.reg 16#5) + 12#64) .word).permitted (s.mem.write32 ((s.reg 16#5) + 8#64) (((s.reg 6#5) - (s.reg 5#5)).setWidth 32)) = true) :
    Executed linked s .at404 (Block.at404.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 g1)

theorem values404 (linked : LinkedImage) (s : CPU) :
    let t := Block.at404.out linked s
    t.pc = (s.pc + 410#64) ∧
    t.mem = ((s.mem.write32 ((s.reg 16#5) + 8#64) (((s.reg 6#5) - (s.reg 5#5)).setWidth 32)).write32 ((s.reg 16#5) + 12#64) (((s.reg 7#5) + (s.reg 5#5)).setWidth 32)) ∧
    t.reg 6#5 = ((s.reg 6#5) - (s.reg 5#5)) ∧
    t.reg 7#5 = ((s.reg 7#5) + (s.reg 5#5)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept404 (linked : LinkedImage) (s : CPU) (x : Reg) (h6 : x ≠ 6#5) (h7 : x ≠ 7#5) :
    (Block.at404.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h6, h7]

theorem trace404 (linked : LinkedImage) (s : CPU) :
    Block.at404.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 ++
      (fetchGranules (s.pc + 6#64) 4 ++ [Access.write ((s.reg 16#5) + 8#64) .word]) ++
      (fetchGranules (s.pc + 10#64) 4 ++ [Access.write ((s.reg 16#5) + 12#64) .word]) ++
      fetchGranules (s.pc + 14#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready420 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 420#64)
    (g0 : (Access.write ((s.reg 16#5) + 8#64) .word).permitted s.mem = true)
    (g1 : (Access.write ((s.reg 16#5) + 12#64) .word).permitted (s.mem.write32 ((s.reg 16#5) + 8#64) ((s.reg 6#5).setWidth 32)) = true) :
    Executed linked s .at420 (Block.at420.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 g1)

theorem values420 (linked : LinkedImage) (s : CPU) :
    let t := Block.at420.out linked s
    t.pc = (if Branch.taken .ne (s.reg 31#5) 2#64 then s.pc + 118#64 else s.pc + 24#64) ∧
    t.mem = ((s.mem.write32 ((s.reg 16#5) + 8#64) ((s.reg 6#5).setWidth 32)).write32 ((s.reg 16#5) + 12#64) ((s.reg 7#5).setWidth 32)) ∧
    t.reg 6#5 = ((s.reg 6#5) + (s.reg 20#5)) ∧
    t.reg 15#5 = ((s.pc + 10#64) + 610#64) ∧
    t.reg 17#5 = 2#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept420 (linked : LinkedImage) (s : CPU) (x : Reg) (h6 : x ≠ 6#5) (h15 : x ≠ 15#5) (h17 : x ≠ 17#5) :
    (Block.at420.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h6, h15, h17]

theorem trace420 (linked : LinkedImage) (s : CPU) :
    Block.at420.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.write ((s.reg 16#5) + 8#64) .word]) ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.write ((s.reg 16#5) + 12#64) .word]) ++
      fetchGranules (s.pc + 8#64) 2 ++
      fetchGranules (s.pc + 10#64) 4 ++
      fetchGranules (s.pc + 14#64) 4 ++
      fetchGranules (s.pc + 18#64) 2 ++
      fetchGranules (s.pc + 20#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
