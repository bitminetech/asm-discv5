import ImportedProofs.Discv5ENRDecode.RISCV64.Save

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {s t initial : CPU}

def SlotsIntact (initial : CPU) (m : Memory) :=
  ∀ i, i < 13 → m.read64 (frameBase initial + slot i) = savedWord initial i

theorem saved_intact (s : CPU) : SlotsIntact s (saveMemory s) :=
  fun i fit => Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ fit (by decide)

theorem restore_ready (pc : s.pc = linkedAddress linked + 1006#64)
    (frame : s.reg 2 = frameBase initial) (reads : FrameAccess initial s.mem .read) :
    Enabled linked s (Block.at1006.code linked) := by
  simp only [Block.code, Enabled, scalar_aligned, scalar_data, Op.accesses, scalar_step, Instruction.step,
    reg_put, reg_advance, pc_put, pc_advance, memory_put, memory_advance, pc, frame,
    BitVec.add_assoc, List.mem_singleton, forall_eq, true_and, and_true]
  simp only [BitVec.reduceAdd, true_and]
  exact ⟨reads 0 (by decide), reads 1 (by decide), reads 2 (by decide), reads 3 (by decide), reads 4 (by decide), reads 5 (by decide), reads 6 (by decide), reads 7 (by decide), reads 8 (by decide), reads 9 (by decide), reads 10 (by decide), reads 11 (by decide), reads 12 (by decide)⟩

theorem restore_pc (linked : LinkedImage) (s : CPU) :
    (Block.at1006.out linked s).pc = s.pc + 26#64 := by
  simp [Block.out, Block.code, runCode, scalar_step, Instruction.step, BitVec.add_assoc]

theorem restore_trace (linked : LinkedImage) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    Block.at1006.trace linked s = Block.at1006.trace linked t := by
  simp only [Block.trace, Block.code, codeEvents, scalar_step, scalar_data,
    Instruction.step, Op.accesses, reg_put, reg_advance, pc_put, pc_advance, pc, sp]
  simp

theorem restore_shape (linked : LinkedImage)
    (frame : s.reg 2 = frameBase initial) (cells : SlotsIntact initial s.mem) :
    let out := Block.at1006.out linked s
    out.reg 2 = frameBase initial ∧ out.reg 10 = s.reg 10 ∧
    (∀ r ∈ saveRegisters, out.reg r = initial.reg r) ∧ out.mem = s.mem := by
  simp only [Block.out, Block.code, runCode, scalar_step, Instruction.step, Width.load,
    reg_put, reg_advance, memory_put, memory_advance, frame, saveRegisters,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_, trivial⟩
  · rfl
  · rfl
  · intro r member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cells 0 (by decide)
    · exact cells 1 (by decide)
    · exact cells 2 (by decide)
    · exact cells 3 (by decide)
    · exact cells 4 (by decide)
    · exact cells 5 (by decide)
    · exact cells 6 (by decide)
    · exact cells 7 (by decide)
    · exact cells 8 (by decide)
    · exact cells 9 (by decide)
    · exact cells 10 (by decide)
    · exact cells 11 (by decide)
    · exact cells 12 (by decide)

end Discv5.ENRDecode.RISCV64
