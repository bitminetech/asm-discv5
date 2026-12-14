import ImportedProofs.Discv5PacketDecode.RISCV64.WhoSequence

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def recordCopySites : List Site := (sites7.drop 16).take 3
def recordCopyOps : List Instruction :=
  [⟨.addi 10 19 224, 4⟩, ⟨.addi 11 22 131, 4⟩, ⟨.load .double 12 19 216, 4⟩]
def recordCopyArgs (s : CPU) : CPU := run recordCopyOps s

theorem record_copy_shape (s : CPU) :
    (recordCopyArgs s).reg 10 = s.reg 19 + 224#64 ∧
    (recordCopyArgs s).reg 11 = s.reg 22 + 131#64 ∧
    (recordCopyArgs s).reg 12 = s.mem.read64 (s.reg 19 + 216#64) ∧
    (recordCopyArgs s).mem = s.mem ∧
    ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → (recordCopyArgs s).reg r = s.reg r := by
  simp (config := {decide := true}) [recordCopyArgs, recordCopyOps, run, Instruction.step,
    Width.load, reg_put, reg_advance, memory_put, memory_advance] ; aesop

theorem record_copy_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 520#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (count : (Access.read (s.reg 19 + 216#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s recordCopySites (recordCopyArgs s) ∧
    (recordCopyArgs s).pc = linkedAddress linked + 532#64 := by
  have order : linearSpans 520 recordCopySites 532 := by decide +kernel
  have code : recordCopySites.filterMap projectedInstruction = recordCopyOps := by decide +kernel
  have members : ∀ site ∈ recordCopySites, site ∈ sites linked := by
    intro site h
    have mem : site ∈ sites7 := List.mem_of_mem_drop (List.mem_of_mem_take h)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (recordCopySites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    intro action h
    simp (config := {decide := true}) [recordCopyOps, Discv5.Reseed.RISCV64.dataTrace,
      Instruction.step, Op.accesses, reg_put, reg_advance] at h
    exact h.symm ▸ count
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  exact path

end Discv5.PacketDecode.RISCV64
