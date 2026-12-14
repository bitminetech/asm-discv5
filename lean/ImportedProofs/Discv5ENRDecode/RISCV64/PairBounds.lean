import ImportedProofs.Discv5ENRDecode.RISCV64.RootBlocks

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

theorem ready314 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 314#64)
    (g0 : (Access.write ((s.reg 2#5) + 112#64) .double).permitted s.mem = true) :
    Executed linked s .at314 (Block.at314.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values314 (linked : LinkedImage) (s : CPU) :
    let t := Block.at314.out linked s
    t.pc = (if Branch.taken .geu (s.reg 25#5) 128#64 then s.pc + 690#64 else s.pc + 12#64) ∧
    t.mem = (s.mem.write64 ((s.reg 2#5) + 112#64) (s.reg 31#5)) ∧
    t.reg 17#5 = 128#64 ∧
    t.reg 24#5 = (s.reg 30#5) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept314 (linked : LinkedImage) (s : CPU) (x : Reg) (h17 : x ≠ 17#5) (h24 : x ≠ 24#5) :
    (Block.at314.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h17, h24]

theorem trace314 (linked : LinkedImage) (s : CPU) :
    Block.at314.trace linked s =
      fetchGranules s.pc 2 ++
      (fetchGranules (s.pc + 2#64) 2 ++ [Access.write ((s.reg 2#5) + 112#64) .double]) ++
      fetchGranules (s.pc + 4#64) 4 ++
      fetchGranules (s.pc + 8#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready326 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 326#64) :
    Executed linked s .at326 (Block.at326.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values326 (linked : LinkedImage) (s : CPU) :
    let t := Block.at326.out linked s
    t.pc = (if Branch.taken .geu ((s.reg 23#5) + 1#64) (s.reg 22#5) then s.pc + 678#64 else s.pc + 8#64) ∧
    t.mem = s.mem ∧
    t.reg 29#5 = ((s.reg 23#5) + 1#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept326 (linked : LinkedImage) (s : CPU) (x : Reg) (h29 : x ≠ 29#5) :
    (Block.at326.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h29]

theorem trace326 (linked : LinkedImage) (s : CPU) :
    Block.at326.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
