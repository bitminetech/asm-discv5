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

theorem ready444 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 444#64)
    (g0 : (Access.read (s.reg 30#5) .byte).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 30#5) + 1#64) .byte).permitted s.mem = true)
    (g2 : (s.reg 15#5).toNat % 2 = 0 ∧ s.mem.canRead (s.reg 15#5) 2 = true)
    (g3 : (Access.read (s.reg 15#5) .byte).permitted s.mem = true ∧ (Access.read ((s.reg 15#5) + 1#64) .byte).permitted s.mem = true) :
    Executed linked s .at444 (Block.at444.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa [BitVec.add_assoc] using (And.intro g0 (And.intro g1 (And.intro g2 g3)))

theorem values444 (linked : LinkedImage) (s : CPU) :
    let t := Block.at444.out linked s
    t.pc = (if Branch.taken .ne ((Width.load .byte s.mem (s.reg 30#5)) ||| ((Width.load .byte s.mem ((s.reg 30#5) + 1#64)) <<< 8)) ((readValue s.mem (s.reg 15#5) 2).zeroExtend 64) then s.pc + 54#64 else s.pc + 22#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = ((Width.load .byte s.mem (s.reg 30#5)) ||| ((Width.load .byte s.mem ((s.reg 30#5) + 1#64)) <<< 8)) ∧
    t.reg 14#5 = ((readValue s.mem (s.reg 15#5) 2).zeroExtend 64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept444 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h14 : x ≠ 14#5) :
    (Block.at444.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h14]

theorem trace444 (linked : LinkedImage) (s : CPU) :
    Block.at444.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read (s.reg 30#5) .byte]) ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 30#5) + 1#64) .byte]) ++
      fetchGranules (s.pc + 8#64) 2 ++
      fetchGranules (s.pc + 10#64) 4 ++
      (fetchGranules (s.pc + 14#64) 4 ++ [Access.read (s.reg 15#5) .byte, Access.read ((s.reg 15#5) + 1#64) .byte]) ++
      fetchGranules (s.pc + 18#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready466 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 466#64) :
    Executed linked s .at466 (Block.at466.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values466 (linked : LinkedImage) (s : CPU) :
    let t := Block.at466.out linked s
    t.pc = (if Branch.taken .ne (s.reg 7#5) 2#64 then s.pc + 538#64 else s.pc + 6#64) ∧
    t.mem = s.mem ∧
    t.reg 17#5 = 2#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept466 (linked : LinkedImage) (s : CPU) (x : Reg) (h17 : x ≠ 17#5) :
    (Block.at466.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h17]

theorem trace466 (linked : LinkedImage) (s : CPU) :
    Block.at466.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready472 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 472#64)
    (g0 : (Access.read (s.reg 6#5) .byte).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 6#5) + 1#64) .byte).permitted s.mem = true)
    (g2 : ((s.reg 15#5) + 2#64).toNat % 2 = 0 ∧ s.mem.canRead ((s.reg 15#5) + 2#64) 2 = true)
    (g3 : (Access.read ((s.reg 15#5) + 2#64) .byte).permitted s.mem = true ∧ (Access.read (((s.reg 15#5) + 2#64) + 1#64) .byte).permitted s.mem = true) :
    Executed linked s .at472 (Block.at472.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa [BitVec.add_assoc] using (And.intro g0 (And.intro g1 (And.intro g2 g3)))

theorem values472 (linked : LinkedImage) (s : CPU) :
    let t := Block.at472.out linked s
    t.pc = (if Branch.taken .ne ((Width.load .byte s.mem (s.reg 6#5)) ||| ((Width.load .byte s.mem ((s.reg 6#5) + 1#64)) <<< 8)) ((readValue s.mem ((s.reg 15#5) + 2#64) 2).zeroExtend 64) then s.pc + 532#64 else s.pc + 20#64) ∧
    t.mem = s.mem ∧
    t.reg 13#5 = ((Width.load .byte s.mem (s.reg 6#5)) ||| ((Width.load .byte s.mem ((s.reg 6#5) + 1#64)) <<< 8)) ∧
    t.reg 14#5 = ((readValue s.mem ((s.reg 15#5) + 2#64) 2).zeroExtend 64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept472 (linked : LinkedImage) (s : CPU) (x : Reg) (h13 : x ≠ 13#5) (h14 : x ≠ 14#5) :
    (Block.at472.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h13, h14]

theorem trace472 (linked : LinkedImage) (s : CPU) :
    Block.at472.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read (s.reg 6#5) .byte]) ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 6#5) + 1#64) .byte]) ++
      fetchGranules (s.pc + 8#64) 2 ++
      fetchGranules (s.pc + 10#64) 2 ++
      (fetchGranules (s.pc + 12#64) 4 ++ [Access.read ((s.reg 15#5) + 2#64) .byte, Access.read (((s.reg 15#5) + 2#64) + 1#64) .byte]) ++
      fetchGranules (s.pc + 16#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready492 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 492#64) :
    Executed linked s .at492 (Block.at492.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values492 (linked : LinkedImage) (s : CPU) :
    let t := Block.at492.out linked s
    t.pc = (s.pc + 322#64) ∧
    t.mem = s.mem ∧
    t.reg 26#5 = ((s.reg 26#5) ||| 1#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept492 (linked : LinkedImage) (s : CPU) (x : Reg) (h26 : x ≠ 26#5) :
    (Block.at492.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h26]

theorem trace492 (linked : LinkedImage) (s : CPU) :
    Block.at492.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready498 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 498#64)
    (g0 : ((s.reg 15#5) + 4#64).toNat % 2 = 0 ∧ s.mem.canRead ((s.reg 15#5) + 4#64) 2 = true)
    (g1 : (Access.read ((s.reg 15#5) + 4#64) .byte).permitted s.mem = true ∧ (Access.read (((s.reg 15#5) + 4#64) + 1#64) .byte).permitted s.mem = true) :
    Executed linked s .at498 (Block.at498.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa [BitVec.add_assoc] using (And.intro g0 g1)

theorem values498 (linked : LinkedImage) (s : CPU) :
    let t := Block.at498.out linked s
    t.pc = (if Branch.taken .ne (s.reg 5#5) ((readValue s.mem ((s.reg 15#5) + 4#64) 2).zeroExtend 64) then s.pc + 316#64 else s.pc + 8#64) ∧
    t.mem = s.mem ∧
    t.reg 14#5 = ((readValue s.mem ((s.reg 15#5) + 4#64) 2).zeroExtend 64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept498 (linked : LinkedImage) (s : CPU) (x : Reg) (h14 : x ≠ 14#5) :
    (Block.at498.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h14]

theorem trace498 (linked : LinkedImage) (s : CPU) :
    Block.at498.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 15#5) + 4#64) .byte, Access.read (((s.reg 15#5) + 4#64) + 1#64) .byte]) ++
      fetchGranules (s.pc + 4#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready506 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 506#64) :
    Executed linked s .at506 (Block.at506.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values506 (linked : LinkedImage) (s : CPU) :
    let t := Block.at506.out linked s
    t.pc = (if Branch.taken .ne (s.reg 7#5) 4#64 then s.pc + 308#64 else s.pc + 6#64) ∧
    t.mem = s.mem ∧
    t.reg 17#5 = 4#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept506 (linked : LinkedImage) (s : CPU) (x : Reg) (h17 : x ≠ 17#5) :
    (Block.at506.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h17]

theorem trace506 (linked : LinkedImage) (s : CPU) :
    Block.at506.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    ori_step, ori_data, ori_align, ori_width, half_step, half_data, half_align, half_width, word_step, word_data, word_align, word_width, mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
