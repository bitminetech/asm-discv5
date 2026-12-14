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

theorem ready334 {s : CPU} {linked : LinkedImage} (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + 334#64)
    (g0 : (Access.write (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) .word).permitted s.mem = true)
    (g1 : (Access.write ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) .word).permitted (s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)) = true)
    (g2 : (Access.read (((s.reg 29#5) <<< 5) + (s.reg 21#5)) .double).permitted ((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)) = true)
    (g3 : (Access.write ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) .word).permitted ((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)) = true)
    (g4 : (Access.read ((((s.reg 29#5) <<< 5) + (s.reg 21#5)) + 8#64) .double).permitted (((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))).setWidth 32)) = true)
    (g5 : (Access.read ((((s.reg 29#5) <<< 5) + (s.reg 21#5)) + 16#64) .double).permitted (((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))).setWidth 32)) = true) :
    Executed linked s .at334 (Block.at334.out linked s) := by
  apply execute_block _ h
  simp (config := {decide := true}) [Enabled, Block.code, scalar_aligned, scalar_data, pc,
    mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (And.intro g0 (And.intro g1 (And.intro g2 (And.intro g3 (And.intro g4 g5)))))

theorem values334 (linked : LinkedImage) (s : CPU) :
    let t := Block.at334.out linked s
    t.pc = (if Branch.taken .eq (((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))) 1#64 then s.pc + 86#64 else s.pc + 52#64) ∧
    t.mem = (((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))).setWidth 32)) ∧
    t.reg 5#5 = (((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))) ∧
    t.reg 6#5 = ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))).setWidth 32)).read64 ((((s.reg 29#5) <<< 5) + (s.reg 21#5)) + 8#64)) ∧
    t.reg 7#5 = ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) ((((s.mem.write32 (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) (((s.reg 30#5) - (s.reg 20#5)).setWidth 32)).write32 ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) ((s.reg 31#5).setWidth 32)).read64 (((s.reg 29#5) <<< 5) + (s.reg 21#5))).setWidth 32)).read64 ((((s.reg 29#5) <<< 5) + (s.reg 21#5)) + 16#64)) ∧
    t.reg 16#5 = (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) ∧
    t.reg 17#5 = 1#64 ∧
    t.reg 28#5 = (((s.reg 29#5) <<< 5) + (s.reg 21#5)) := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_pc, branch_mem, branch_reg, jump_reg]
  simp (config := {decide := true}) [mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

theorem kept334 (linked : LinkedImage) (s : CPU) (x : Reg) (h5 : x ≠ 5#5) (h6 : x ≠ 6#5) (h7 : x ≠ 7#5) (h16 : x ≠ 16#5) (h17 : x ≠ 17#5) (h28 : x ≠ 28#5) :
    (Block.at334.out linked s).reg x = s.reg x := by
  simp only [Block.out, Block.code, runCode, scalar_step, branch_reg, jump_reg]
  by_cases z : x = 0#5
  · rw [z, rv_zero, rv_zero]
  simp [mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero, z, h5, h6, h7, h16, h17, h28]

theorem trace334 (linked : LinkedImage) (s : CPU) :
    Block.at334.trace linked s =
      fetchGranules s.pc 4 ++
      fetchGranules (s.pc + 4#64) 2 ++
      fetchGranules (s.pc + 6#64) 2 ++
      fetchGranules (s.pc + 8#64) 4 ++
      fetchGranules (s.pc + 12#64) 4 ++
      fetchGranules (s.pc + 16#64) 2 ++
      fetchGranules (s.pc + 18#64) 4 ++
      (fetchGranules (s.pc + 22#64) 4 ++ [Access.write (((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) .word]) ++
      (fetchGranules (s.pc + 26#64) 4 ++ [Access.write ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 4#64) .word]) ++
      (fetchGranules (s.pc + 30#64) 4 ++ [Access.read (((s.reg 29#5) <<< 5) + (s.reg 21#5)) .double]) ++
      (fetchGranules (s.pc + 34#64) 4 ++ [Access.write ((((s.reg 19#5) + 136#64) + ((s.reg 25#5) * 24#64)) + 16#64) .word]) ++
      (fetchGranules (s.pc + 38#64) 4 ++ [Access.read ((((s.reg 29#5) <<< 5) + (s.reg 21#5)) + 8#64) .double]) ++
      (fetchGranules (s.pc + 42#64) 4 ++ [Access.read ((((s.reg 29#5) <<< 5) + (s.reg 21#5)) + 16#64) .double]) ++
      fetchGranules (s.pc + 46#64) 2 ++
      fetchGranules (s.pc + 48#64) 4 := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, List.append_assoc,
    mul_step, sub_step, mul_operands, sub_operands, mul_aligned, sub_aligned, mul_width, sub_width, scalar_step, Instruction.step, pc_put, pc_advance, pc_write, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, memory_write, Width.load, Width.store, Op.accesses, BitVec.add_assoc, rv_zero]

end Discv5.ENRDecode.RISCV64
