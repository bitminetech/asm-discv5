import ImportedProofs.Discv5ENRDecode.RISCV64.Rows

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 250000


set_option linter.unusedSimpArgs false

theorem rv_zero (s : CPU) : s.reg 0#5 = 0#64 := rfl

theorem ready106 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 106#64)
    (g0 : (Access.read (((s.reg 18#5) + 480#64) + 8#64) .double).permitted s.mem = true)
    (g1 : (Access.read (((s.reg 18#5) + 480#64) + 16#64) .double).permitted s.mem = true)
    (g2 : (Access.read (((s.reg 18#5) + 480#64) + (s.mem.read64 (((s.reg 18#5) + 480#64) + 8#64))) .double).permitted s.mem = true) :
    Executed linked s .at106 (Block.at106.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using And.intro g0 (And.intro g1 g2)

theorem values106 (linked : LinkedImage) (s : CPU) :
    let t := Block.at106.out linked s
    t.pc = (if Branch.taken .ne (s.mem.read64 (((s.reg 18#5) + 480#64) + (s.mem.read64 (((s.reg 18#5) + 480#64) + 8#64)))) 2#64 then s.pc + 898#64 else s.pc + 26#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 (((s.reg 18#5) + 480#64) + (s.mem.read64 (((s.reg 18#5) + 480#64) + 8#64)))) ∧
    t.reg 6#5 = ((s.reg 18#5) + 480#64) ∧
    t.reg 7#5 = (s.mem.read64 (((s.reg 18#5) + 480#64) + 8#64)) ∧
    t.reg 17#5 = 2#64 ∧
    t.reg 21#5 = (((s.reg 18#5) + 480#64) + (s.mem.read64 (((s.reg 18#5) + 480#64) + 8#64))) ∧
    t.reg 22#5 = (s.mem.read64 (((s.reg 18#5) + 480#64) + 16#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept106 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h6 : x ≠ 6#5) (h7 : x ≠ 7#5) (h17 : x ≠ 17#5) (h21 : x ≠ 21#5) (h22 : x ≠ 22#5) :
    (Block.at106.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h6, h7, h17, h21, h22]

theorem trace106 (linked : LinkedImage) (s : CPU) :
    Block.at106.trace linked s =
      fetchGranules s.pc 4 ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read (((s.reg 18#5) + 480#64) + 8#64) .double]) ++
      fetchGranules (s.pc + 8#64) 4 ++
      (fetchGranules (s.pc + 12#64) 4 ++ [Access.read (((s.reg 18#5) + 480#64) + 16#64) .double]) ++
      (fetchGranules (s.pc + 16#64) 4 ++ [Access.read (((s.reg 18#5) + 480#64) + (s.mem.read64 (((s.reg 18#5) + 480#64) + 8#64))) .double]) ++
      fetchGranules (s.pc + 20#64) 2 ++
      fetchGranules (s.pc + 22#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready132 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 132#64) :
    Executed linked s .at132 (Block.at132.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values132 (linked : LinkedImage) (s : CPU) :
    let t := Block.at132.out linked s
    t.pc = (if Branch.taken .geu 1#64 (s.reg 22#5) then s.pc + 872#64 else s.pc + 6#64) ∧
    t.mem = s.mem ∧
    t.reg 17#5 = 1#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept132 (linked : LinkedImage) (s : CPU) (x : Reg) (h17 : x ≠ 17#5) :
    (Block.at132.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h17]

theorem trace132 (linked : LinkedImage) (s : CPU) :
    Block.at132.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready138 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 138#64)
    (g0 : (Access.read ((s.reg 21#5) + 32#64) .double).permitted s.mem = true) :
    Executed linked s .at138 (Block.at138.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values138 (linked : LinkedImage) (s : CPU) :
    let t := Block.at138.out linked s
    t.pc = (if Branch.taken .ne (s.mem.read64 ((s.reg 21#5) + 32#64)) 1#64 then s.pc + 866#64 else s.pc + 14#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 ((s.reg 21#5) + 32#64)) ∧
    t.reg 17#5 = 1#64 ∧
    t.reg 28#5 = ((s.reg 21#5) + 32#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept138 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h17 : x ≠ 17#5) (h28 : x ≠ 28#5) :
    (Block.at138.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h17, h28]

theorem trace138 (linked : LinkedImage) (s : CPU) :
    Block.at138.trace linked s =
      fetchGranules s.pc 4 ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 21#5) + 32#64) .double]) ++
      fetchGranules (s.pc + 8#64) 2 ++
      fetchGranules (s.pc + 10#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready152 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 152#64)
    (g0 : (Access.read ((s.reg 28#5) + 16#64) .double).permitted s.mem = true) :
    Executed linked s .at152 (Block.at152.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values152 (linked : LinkedImage) (s : CPU) :
    let t := Block.at152.out linked s
    t.pc = (if Branch.taken .ne (s.mem.read64 ((s.reg 28#5) + 16#64)) 64#64 then s.pc + 852#64 else s.pc + 12#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 ((s.reg 28#5) + 16#64)) ∧
    t.reg 17#5 = 64#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept152 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h17 : x ≠ 17#5) :
    (Block.at152.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h17]

theorem trace152 (linked : LinkedImage) (s : CPU) :
    Block.at152.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 28#5) + 16#64) .double]) ++
      fetchGranules (s.pc + 4#64) 4 ++
      fetchGranules (s.pc + 8#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready164 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 164#64)
    (g0 : (Access.write ((s.reg 2#5) + 120#64) .double).permitted s.mem = true) :
    Executed linked s .at164 (Block.at164.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values164 (linked : LinkedImage) (s : CPU) :
    let t := Block.at164.out linked s
    t.pc = (if Branch.taken .geu 2#64 (s.reg 22#5) then s.pc + 840#64 else s.pc + 8#64) ∧
    t.mem = (s.mem.write64 ((s.reg 2#5) + 120#64) (s.reg 28#5)) ∧
    t.reg 17#5 = 2#64 := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept164 (linked : LinkedImage) (s : CPU) (x : Reg) (h17 : x ≠ 17#5) :
    (Block.at164.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h17]

theorem trace164 (linked : LinkedImage) (s : CPU) :
    Block.at164.trace linked s =
      (fetchGranules s.pc 2 ++ [Access.write ((s.reg 2#5) + 120#64) .double]) ++
      fetchGranules (s.pc + 2#64) 2 ++
      fetchGranules (s.pc + 4#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready172 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 172#64)
    (g0 : (Access.read ((s.reg 21#5) + 64#64) .double).permitted s.mem = true) :
    Executed linked s .at172 (Block.at172.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values172 (linked : LinkedImage) (s : CPU) :
    let t := Block.at172.out linked s
    t.pc = (if Branch.taken .ne (s.mem.read64 ((s.reg 21#5) + 64#64)) 1#64 then s.pc + 832#64 else s.pc + 14#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (s.mem.read64 ((s.reg 21#5) + 64#64)) ∧
    t.reg 17#5 = 1#64 ∧
    t.reg 28#5 = ((s.reg 21#5) + 64#64) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept172 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h17 : x ≠ 17#5) (h28 : x ≠ 28#5) :
    (Block.at172.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h17, h28]

theorem trace172 (linked : LinkedImage) (s : CPU) :
    Block.at172.trace linked s =
      fetchGranules s.pc 4 ++
      (fetchGranules (s.pc + 4#64) 4 ++ [Access.read ((s.reg 21#5) + 64#64) .double]) ++
      fetchGranules (s.pc + 8#64) 2 ++
      fetchGranules (s.pc + 10#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready186 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 186#64)
    (g0 : (Access.read ((s.reg 28#5) + 8#64) .double).permitted s.mem = true)
    (g1 : (Access.read ((s.reg 28#5) + 16#64) .double).permitted s.mem = true) :
    Executed linked s .at186 (Block.at186.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact ⟨g0, g1⟩

theorem values186 (linked : LinkedImage) (s : CPU) :
    let t := Block.at186.out linked s
    t.pc = (if Branch.taken .ltu 8#64 (s.mem.read64 ((s.reg 28#5) + 16#64)) then s.pc + 818#64 else s.pc + 16#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = 8#64 ∧
    t.reg 6#5 = ((s.mem.read64 ((s.reg 28#5) + 8#64)) + (s.reg 20#5)) ∧
    t.reg 7#5 = (s.mem.read64 ((s.reg 28#5) + 16#64)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept186 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h6 : x ≠ 6#5) (h7 : x ≠ 7#5) :
    (Block.at186.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h6, h7]

theorem trace186 (linked : LinkedImage) (s : CPU) :
    Block.at186.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read ((s.reg 28#5) + 8#64) .double]) ++
      fetchGranules (s.pc + 4#64) 2 ++
      (fetchGranules (s.pc + 6#64) 4 ++ [Access.read ((s.reg 28#5) + 16#64) .double]) ++
      fetchGranules (s.pc + 10#64) 2 ++
      fetchGranules (s.pc + 12#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready202 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 202#64) :
    Executed linked s .at202 (Block.at202.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values202 (linked : LinkedImage) (s : CPU) :
    let t := Block.at202.out linked s
    t.pc = (if Branch.taken .eq (s.reg 7#5) 0#64 then s.pc + 12#64 else s.pc + 4#64) ∧
    t.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept202 (linked : LinkedImage) (s : CPU) (x : Reg)  :
    (Block.at202.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]

theorem trace202 (linked : LinkedImage) (s : CPU) :
    Block.at202.trace linked s =
      fetchGranules s.pc 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready206 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 206#64)
    (g0 : (Access.read (s.reg 6#5) .byte).permitted s.mem = true) :
    Executed linked s .at206 (Block.at206.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  exact g0

theorem values206 (linked : LinkedImage) (s : CPU) :
    let t := Block.at206.out linked s
    t.pc = (if Branch.taken .eq (Width.load .byte s.mem (s.reg 6#5)) 0#64 then s.pc + 798#64 else s.pc + 8#64) ∧
    t.mem = s.mem ∧
    t.reg 5#5 = (Width.load .byte s.mem (s.reg 6#5)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept206 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) :
    (Block.at206.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5]

theorem trace206 (linked : LinkedImage) (s : CPU) :
    Block.at206.trace linked s =
      (fetchGranules s.pc 4 ++ [Access.read (s.reg 6#5) .byte]) ++
      fetchGranules (s.pc + 4#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem ready214 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 214#64) :
    Executed linked s .at214 (Block.at214.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem values214 (linked : LinkedImage) (s : CPU) :
    let t := Block.at214.out linked s
    t.pc = (s.pc + 4#64) ∧
    t.mem = s.mem ∧
    t.reg 10#5 = (s.reg 6#5) ∧
    t.reg 11#5 = (s.reg 7#5) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg]
  simp (config := {decide := true}) [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept214 (linked : LinkedImage) (s : CPU) (x : Reg) (h10 : x ≠ 10#5) (h11 : x ≠ 11#5) :
    (Block.at214.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg]
  by_cases z : x = 0#5
  · subst x; rfl
  simp [scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h10, h11]

theorem trace214 (linked : LinkedImage) (s : CPU) :
    Block.at214.trace linked s =
      fetchGranules s.pc 2 ++
      fetchGranules (s.pc + 2#64) 2 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
