import ImportedProofs.Discv5PacketDecode.RISCV64.MaskGrants

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ctrArgsSites (linked : LinkedImage) : List Site := ((sites2 linked).drop 8).take 4
def ctrInstructions : List Instruction :=
  [⟨.add 10 0 18, 2⟩, ⟨.add 11 0 19, 2⟩, ⟨.addi 12 2 112, 2⟩, ⟨.addi 13 2 632, 2⟩]

def ctrArgs (s : CPU) : CPU := run ctrInstructions s

theorem ctr_args_shape (s : CPU) :
    (ctrArgs s).reg 10 = s.reg 18 ∧ (ctrArgs s).reg 11 = s.reg 19 ∧
    (ctrArgs s).reg 12 = s.reg 2 + 112#64 ∧ (ctrArgs s).reg 13 = s.reg 2 + 632#64 ∧
    (ctrArgs s).reg 2 = s.reg 2 ∧ (ctrArgs s).mem = s.mem := by
  simp only [ctrArgs, ctrInstructions, run, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true})
  rfl

theorem ctr_args_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 142#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s (ctrArgsSites linked) (ctrArgs s) ∧
    (ctrArgs s).pc = linkedAddress linked + 150#64 := by
  have order : linearSpans 142 (ctrArgsSites linked) 150 := by cases linked <;> decide +kernel
  have exactCode : (ctrArgsSites linked).filterMap projectedInstruction = ctrInstructions := by
    cases linked <;> decide +kernel
  have block : ∀ site ∈ ctrArgsSites linked, site ∈ sites linked := by
    intro site member
    have present : site ∈ sites2 linked := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      ((ctrArgsSites linked).filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [exactCode]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have path := (LinearMemory.of_trace order loaded x grants).replay order block
    (image_fits linked) (image_aligned linked) pc
  rw [exactCode] at path
  exact path

end Discv5.PacketDecode.RISCV64
