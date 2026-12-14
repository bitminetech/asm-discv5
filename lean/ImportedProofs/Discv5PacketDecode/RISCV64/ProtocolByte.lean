import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolArgs

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def protocolByteSites (linked : LinkedImage) : List Site := (sites2 linked).drop 17 ++ sites3.take 1

def protocolByteInstructions : List Instruction :=
  [⟨.add 28 22 5, 4⟩, ⟨.load .byte 28 28 0, 4⟩,
   ⟨.add 29 7 5, 4⟩, ⟨.load .byte 29 29 0, 4⟩]

def protocolByte (s : CPU) : CPU := run protocolByteInstructions s

theorem protocol_byte_memory (s : CPU) : (protocolByte s).mem = s.mem := rfl

theorem protocol_byte_registers (s : CPU) :
    (protocolByte s).reg 28 = (s.mem.read8 (s.reg 22 + s.reg 5)).zeroExtend 64 ∧
    (protocolByte s).reg 29 = (s.mem.read8 (s.reg 7 + s.reg 5)).zeroExtend 64 ∧
    ∀ r, r ≠ 28 → r ≠ 29 → (protocolByte s).reg r = s.reg r := by
  simp only [protocolByte, protocolByteInstructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.load, reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true}) [BitVec.add_zero]
  intro r a b
  by_cases z : r = 0#5
  · subst r; rfl
  · simp [z, a, b]

theorem protocol_byte_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 168#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (clear : (Access.read (s.reg 22 + s.reg 5) .byte).permitted s.mem = true)
    (literal : (Access.read (s.reg 7 + s.reg 5) .byte).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s (protocolByteSites linked) (protocolByte s) ∧
    (protocolByte s).pc = linkedAddress linked + 184#64 := by
  have order : linearSpans 168 (protocolByteSites linked) 184 := by cases linked <;> decide +kernel
  have exactCode : (protocolByteSites linked).filterMap projectedInstruction = protocolByteInstructions := by
    cases linked <;> decide +kernel
  have block : ∀ site ∈ protocolByteSites linked, site ∈ sites linked := by
    intro site member
    unfold protocolByteSites at member
    unfold sites
    simp only [List.mem_append] at member ⊢
    rcases member with present | present
    · have here : site ∈ sites2 linked := List.mem_of_mem_drop present
      tauto
    · have here : site ∈ sites3 := List.mem_of_mem_take present
      tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      ((protocolByteSites linked).filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [exactCode]
    intro action h
    simp (config := {decide := true}) [protocolByteInstructions, Discv5.Reseed.RISCV64.dataTrace,
      Instruction.step, Op.accesses, reg_put, reg_advance] at h
    rcases h with rfl | rfl
    · exact clear
    · exact literal
  have path := (LinearMemory.of_trace order loaded x grants).replay order block
    (image_fits linked) (image_aligned linked) pc
  rw [exactCode] at path
  exact path

end Discv5.PacketDecode.RISCV64
