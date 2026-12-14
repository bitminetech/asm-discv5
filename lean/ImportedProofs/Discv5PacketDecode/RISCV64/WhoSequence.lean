import ImportedProofs.Discv5PacketDecode.RISCV64.AuthCopyArgs

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def sequenceSites : List Site := (sites6.drop 5).take 2
def sequenceOps : List Instruction := [⟨.addi 10 22 16, 4⟩, ⟨.addi 11 0 8, 2⟩]
def sequenceArgs (s : CPU) : CPU := run sequenceOps s

theorem sequence_args_shape (s : CPU) :
    (sequenceArgs s).reg 10 = s.reg 22 + 16#64 ∧ (sequenceArgs s).reg 11 = 8#64 ∧
    (sequenceArgs s).mem = s.mem ∧
    ∀ r, r ≠ 10#5 → r ≠ 11#5 → (sequenceArgs s).reg r = s.reg r := by
  simp (config := {decide := true}) [sequenceArgs, sequenceOps, run, Instruction.step, reg_put,
    reg_advance, memory_put, memory_advance] ; aesop

theorem sequence_args_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 404#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s sequenceSites (sequenceArgs s) ∧
    (sequenceArgs s).pc = linkedAddress linked + 410#64 := by
  have order : linearSpans 404 sequenceSites 410 := by decide +kernel
  have code : sequenceSites.filterMap projectedInstruction = sequenceOps := by decide +kernel
  have members : ∀ site ∈ sequenceSites, site ∈ sites linked := by
    intro site h
    have mem : site ∈ sites6 := List.mem_of_mem_drop (List.mem_of_mem_take h)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (sequenceSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  exact path

def sequenceStore (s : CPU) : CPU := (⟨.store .double 10 19 88, 4⟩ : Instruction).step s

theorem sequence_store_shape (s : CPU) :
    (sequenceStore s).mem = s.mem.write64 (s.reg 19 + 88#64) (s.reg 10) ∧
    ∀ r, (sequenceStore s).reg r = s.reg r := by
  exact ⟨rfl, fun _ => rfl⟩

theorem sequence_store_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 414#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (write : (Access.write (s.reg 19 + 88#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s [sites6[8]] (sequenceStore s) ∧
    (sequenceStore s).pc = linkedAddress linked + 418#64 := by
  refine ⟨local_step (linked := linked) (offset := 414) (site := sites6[8])
    (by cases linked <;> rfl) rfl (by decide +kernel) pc loaded exec ?_, ?_⟩
  · intro action h
    simp [Op.accesses] at h
    exact h.symm ▸ write
  · change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl

end Discv5.PacketDecode.RISCV64
