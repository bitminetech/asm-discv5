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

theorem jump_reg (s : CPU) (x : Reg) (n : Nat) (d : Addr) :
    ((⟨.jump d, n⟩ : Instruction).step s).reg x = s.reg x := rfl

theorem ready268 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 268#64)
    (g0 : (Access.read ((s.reg 2#5) + 112#64) .double).permitted s.mem = true) :
    Executed linked s .at268 (Block.at268.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values268 (linked : LinkedImage) (s : CPU) :
    let t := Block.at268.out linked s
    t.pc = (s.pc + 4#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = 0#64 ∧
    t.reg 15#5 = (s.mem.read64 ((s.reg 2#5) + 112#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept268 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h15 : x ≠ 15#5) :
    (Block.at268.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h15]

theorem trace268 (linked : LinkedImage) (s : CPU) :
    Block.at268.trace linked s =
      (fetchGranules s.pc 2 ++ [Access.read ((s.reg 2#5) + 112#64) .double]) ++
      fetchGranules (s.pc + 2#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready272 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 272#64) :
    Executed linked s .at272 (Block.at272.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values272 (linked : LinkedImage) (s : CPU) :
    let t := Block.at272.out linked s
    t.pc = (if Branch.taken .ltu (s.reg 5#5) (s.reg 15#5) then s.pc + 10#64 else s.pc + 4#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept272 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at272.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]

theorem trace272 (linked : LinkedImage) (s : CPU) :
    Block.at272.trace linked s =
      fetchGranules s.pc 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready276 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 276#64) :
    Executed linked s .at276 (Block.at276.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values276 (linked : LinkedImage) (s : CPU) :
    let t := Block.at276.out linked s
    t.pc = (if Branch.taken .ltu (s.reg 15#5) (s.reg 31#5) then s.pc + 38#64 else s.pc + 4#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept276 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at276.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]

theorem trace276 (linked : LinkedImage) (s : CPU) :
    Block.at276.trace linked s =
      fetchGranules s.pc 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready280 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 280#64) :
    Executed linked s .at280 (Block.at280.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values280 (linked : LinkedImage) (s : CPU) :
    let t := Block.at280.out linked s
    t.pc = (s.pc + 724#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept280 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at280.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]

theorem trace280 (linked : LinkedImage) (s : CPU) :
    Block.at280.trace linked s =
      fetchGranules s.pc 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready282 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 282#64) :
    Executed linked s .at282 (Block.at282.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values282 (linked : LinkedImage) (s : CPU) :
    let t := Block.at282.out linked s
    t.pc = (if Branch.taken .geu (s.reg 5#5) (s.reg 31#5) then s.pc + 722#64 else s.pc + 4#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept282 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at282.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]

theorem trace282 (linked : LinkedImage) (s : CPU) :
    Block.at282.trace linked s =
      fetchGranules s.pc 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready286 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 286#64)
    (g0 : (Access.read ((s.reg 24#5) + (s.reg 5#5)) .byte).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 30#5) + (s.reg 5#5)) .byte).permitted s.mem = true) :
    Executed linked s .at286 (Block.at286.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact ⟨g0, g1⟩

theorem values286 (linked : LinkedImage) (s : CPU) :
    let t := Block.at286.out linked s
    t.pc = (if Branch.taken .ltu (Width.load .byte s.mem ((s.reg 24#5) + (s.reg 5#5))) (Width.load .byte s.mem ((s.reg 30#5) + (s.reg 5#5))) then s.pc + 28#64 else s.pc + 20#64) ∧
    t.mem = s.mem ∧
    t.reg 6#5 = (Width.load .byte s.mem ((s.reg 24#5) + (s.reg 5#5))) ∧
    t.reg 7#5 = (Width.load .byte s.mem ((s.reg 30#5) + (s.reg 5#5))) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept286 (linked : LinkedImage) (s : CPU) (x : Reg) (h6 : x ≠ 6#5) (h7 : x ≠ 7#5) :
    (Block.at286.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h6, h7]

theorem trace286 (linked : LinkedImage) (s : CPU) :
    Block.at286.trace linked s =
      fetchGranules s.pc 4 ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 24#5) + (s.reg 5#5)) .byte]) ++
      fetchGranules (s.pc + 8#64) 4 ++
      (fetchGranules (s.pc + 12#64) 4 ++ [Access.read ((s.reg 30#5) + (s.reg 5#5)) .byte]) ++
      fetchGranules (s.pc + 16#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready306 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 306#64) :
    Executed linked s .at306 (Block.at306.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values306 (linked : LinkedImage) (s : CPU) :
    let t := Block.at306.out linked s
    t.pc = (if Branch.taken .ltu (s.reg 7#5) (s.reg 6#5) then s.pc + 698#64 else s.pc + 4#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept306 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at306.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]

theorem trace306 (linked : LinkedImage) (s : CPU) :
    Block.at306.trace linked s =
      fetchGranules s.pc 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready310 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 310#64) :
    Executed linked s .at310 (Block.at310.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

private def increment (s : CPU) := (s.advance 2).put 5 (s.reg 5 + 1#64)

private theorem step310 (linked : LinkedImage) (s : CPU) :
    Block.at310.out linked s = {increment s with pc := (increment s).pc + (-40#64)} := rfl

private theorem increment_reg (s : CPU) (x : Reg) (pc : Addr) :
    ({increment s with pc := pc} : CPU).reg x = (increment s).reg x := rfl

theorem values310 (linked : LinkedImage) (s : CPU) :
    let t := Block.at310.out linked s
    t.pc = s.pc + 2#64 + (-40#64) ∧ t.mem = s.mem ∧ t.reg 5#5 = s.reg 5#5 + 1#64 := by
  rw [step310]
  refine ⟨rfl, rfl, (increment_reg s 5 _).trans ?_⟩
  change (increment s).reg 5 = _
  simp (config := {decide := true}) [increment, reg_put]

theorem kept310 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5) :
    (Block.at310.out linked s).reg x = s.reg x := by
  rw [step310, increment_reg, increment, reg_put, if_neg h5]
  by_cases z : x = 0
  · subst x; rfl
  rw [if_neg z, reg_advance]

theorem trace310 (linked : LinkedImage) (s : CPU) :
    Block.at310.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
