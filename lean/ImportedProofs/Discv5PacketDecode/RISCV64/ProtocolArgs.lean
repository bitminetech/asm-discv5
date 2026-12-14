import ImportedProofs.Discv5PacketDecode.RISCV64.CtrArgs

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def protocolPrelude (linked : LinkedImage) : List Site := ((sites2 linked).drop 13).take 4
def protocolInstructions : List Instruction :=
  [⟨.addi 22 2 656, 4⟩, ⟨.auipc 7 0, 4⟩, ⟨.addi 7 7 1130, 4⟩, ⟨.addi 5 0 0, 2⟩]

def protocolArgs (s : CPU) : CPU := run protocolInstructions s

theorem protocol_args_shape (s : CPU) :
    (protocolArgs s).reg 22 = s.reg 2 + 656#64 ∧
    (protocolArgs s).reg 7 = s.pc + 1134#64 ∧
    (protocolArgs s).reg 5 = 0#64 ∧ (protocolArgs s).mem = s.mem := by
  simp only [protocolArgs, protocolInstructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, reg_put, reg_advance, memory_put, memory_advance, pc_put, pc_advance]
  simp (config := {decide := true}); simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem literal_from_pc {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 154#64) :
    (protocolArgs s).reg 7 = literalAddress linked := by
  rw [(protocol_args_shape s).2.1, pc, BitVec.add_assoc]
  rfl

theorem protocol_args_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 154#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s (protocolPrelude linked) (protocolArgs s) ∧
    (protocolArgs s).pc = linkedAddress linked + 168#64 := by
  have order : linearSpans 154 (protocolPrelude linked) 168 := by cases linked <;> decide +kernel
  have exactCode : (protocolPrelude linked).filterMap projectedInstruction = protocolInstructions := by
    cases linked <;> decide +kernel
  have block : ∀ site ∈ protocolPrelude linked, site ∈ sites linked := by
    intro site member
    have present : site ∈ sites2 linked := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      ((protocolPrelude linked).filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [exactCode]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have path := (LinearMemory.of_trace order loaded x grants).replay order block
    (image_fits linked) (image_aligned linked) pc
  rw [exactCode] at path
  exact path

end Discv5.PacketDecode.RISCV64
