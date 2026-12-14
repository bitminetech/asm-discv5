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

theorem ready222 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 222#64)
    (g0 : (Access.write ((s.reg 19#5) + 72#64) .double).permitted s.mem = true) :
    Executed linked s .at222 (Block.at222.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values222 (linked : LinkedImage) (s : CPU) :
    let t := Block.at222.out linked s
    t.pc = (s.pc + 12#64) ∧
    t.mem = (s.mem.write64 ((s.reg 19#5) + 72#64) (s.reg 10#5)) ∧
    t.reg 23#5 = 3#64 ∧
    t.reg 24#5 = 0#64 ∧
    t.reg 25#5 = 0#64 ∧
    t.reg 26#5 = 0#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept222 (linked : LinkedImage) (s : CPU) (x : Reg) (h23 : x ≠ 23#5) (h24 : x ≠ 24#5) (h25 : x ≠ 25#5) (h26 : x ≠ 26#5) :
    (Block.at222.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h23, h24, h25, h26]

theorem trace222 (linked : LinkedImage) (s : CPU) :
    Block.at222.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.write ((s.reg 19#5) + 72#64) .double]) ++
      fetchGranules (s.pc + 4#64) 2 ++
      fetchGranules (s.pc + 6#64) 2 ++
      fetchGranules (s.pc + 8#64) 2 ++
      fetchGranules (s.pc + 10#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready234 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 234#64) :
    Executed linked s .at234 (Block.at234.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values234 (linked : LinkedImage) (s : CPU) :
    let t := Block.at234.out linked s
    t.pc = (if Branch.taken .geu (s.reg 23#5) (s.reg 22#5) then s.pc + 602#64 else s.pc + 4#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept234 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at234.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]

theorem trace234 (linked : LinkedImage) (s : CPU) :
    Block.at234.trace linked s =
      fetchGranules s.pc 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready238 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 238#64)
    (g0 : (Access.read (((s.reg 23#5) <<< 5) + (s.reg 21#5)) .double).permitted s.mem = true) :
    Executed linked s .at238 (Block.at238.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values238 (linked : LinkedImage) (s : CPU) :
    let t := Block.at238.out linked s
    t.pc = (if Branch.taken .ne (s.mem.read64 (((s.reg 23#5) <<< 5) + (s.reg 21#5))) 1#64 then s.pc + 766#64 else s.pc + 16#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 (((s.reg 23#5) <<< 5) + (s.reg 21#5))) ∧
    t.reg 17#5 = 1#64 ∧
    t.reg 28#5 = (((s.reg 23#5) <<< 5) + (s.reg 21#5)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept238 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h17 : x ≠ 17#5) (h28 : x ≠ 28#5) :
    (Block.at238.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h17, h28]

theorem trace238 (linked : LinkedImage) (s : CPU) :
    Block.at238.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 ++
      (fetchGranules (s.pc + 6#64) 4 ++ [Access.read (((s.reg 23#5) <<< 5) + (s.reg 21#5)) .double]) ++
      fetchGranules (s.pc + 10#64) 2 ++
      fetchGranules (s.pc + 12#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready254 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 254#64)
    (g0 : (Access.read ((s.reg 28#5) + 8#64) .double).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 28#5) + 16#64) .double).permitted s.mem = true) :
    Executed linked s .at254 (Block.at254.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact ⟨g0, g1⟩

theorem values254 (linked : LinkedImage) (s : CPU) :
    let t := Block.at254.out linked s
    t.pc = (if Branch.taken .eq (s.reg 24#5) 0#64 then s.pc + 60#64 else s.pc + 14#64) ∧
    t.mem = s.mem ∧
    t.reg 30#5 = ((s.mem.read64 ((s.reg 28#5) + 8#64)) + (s.reg 20#5)) ∧
    t.reg 31#5 = (s.mem.read64 ((s.reg 28#5) + 16#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept254 (linked : LinkedImage) (s : CPU) (x : Reg) (h30 : x ≠ 30#5) (h31 : x ≠ 31#5) :
    (Block.at254.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h30, h31]

theorem trace254 (linked : LinkedImage) (s : CPU) :
    Block.at254.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 28#5) + 8#64) .double]) ++
      fetchGranules (s.pc + 4#64) 2 ++
      (fetchGranules (s.pc + 6#64) 4 ++ [Access.read ((s.reg 28#5) + 16#64) .double]) ++
      fetchGranules (s.pc + 10#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
