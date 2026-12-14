import ImportedProofs.Discv5PacketDecode.RISCV64.Clamp

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def descriptorSites (linked : LinkedImage) : List Site :=
  sites1.drop 12 ++ (sites2 linked).take 7

def descriptorInstructions : List Instruction :=
  [⟨.addi 7 2 112, 4⟩, ⟨.store .double 5 7 16, 4⟩, ⟨.addi 17 0 520, 4⟩,
   ⟨.store .double 17 7 0, 4⟩, ⟨.addi 17 0 24, 2⟩, ⟨.store .double 17 7 8, 4⟩,
   ⟨.addi 7 2 632, 4⟩, ⟨.store .double 0 7 16, 4⟩, ⟨.addi 17 0 520, 4⟩,
   ⟨.store .double 17 7 0, 4⟩, ⟨.addi 17 0 24, 2⟩, ⟨.store .double 17 7 8, 4⟩,
   ⟨.addi 10 2 136, 2⟩, ⟨.addi 11 20 16, 4⟩, ⟨.add 12 0 5, 2⟩]

def descriptorMemory (s : CPU) : Memory :=
  let sp := s.reg 2
  let inputCount := s.mem.write64 (sp + 128#64) (s.reg 5)
  let inputSize := inputCount.write64 (sp + 112#64) 520#64
  let inputOffset := inputSize.write64 (sp + 120#64) 24#64
  let outputCount := inputOffset.write64 (sp + 648#64) 0#64
  let outputSize := outputCount.write64 (sp + 632#64) 520#64
  outputSize.write64 (sp + 640#64) 24#64

def descriptorArgs (s : CPU) : CPU := run descriptorInstructions s

theorem descriptor_instructions (linked : LinkedImage) :
    (descriptorSites linked).filterMap projectedInstruction = descriptorInstructions := by
  cases linked <;> decide +kernel

theorem descriptor_shape (s : CPU) :
    (descriptorArgs s).reg 10 = s.reg 2 + 136#64 ∧
    (descriptorArgs s).reg 11 = s.reg 20 + 16#64 ∧
    (descriptorArgs s).reg 12 = s.reg 5 ∧
    (descriptorArgs s).reg 2 = s.reg 2 ∧
    (descriptorArgs s).reg 18 = s.reg 18 ∧
    (descriptorArgs s).reg 19 = s.reg 19 ∧
    (descriptorArgs s).reg 20 = s.reg 20 ∧
    (descriptorArgs s).reg 21 = s.reg 21 ∧ (descriptorArgs s).mem = descriptorMemory s := by
  simp only [descriptorArgs, descriptorInstructions, descriptorMemory, run, List.foldl_cons,
    List.foldl_nil, Instruction.step, Width.store, reg_put, reg_advance, reg_write, memory_put,
    memory_advance, memory_write]
  simp (config := {decide := true}); simp only [BitVec.add_assoc, BitVec.reduceAdd]

def descriptorTrace (s : CPU) : List Access :=
  [128,112,120,648,632,640].map fun i => .write (s.reg 2 + i) .double

theorem descriptor_trace (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace descriptorInstructions s = descriptorTrace s := by
  simp only [descriptorInstructions, descriptorTrace, Discv5.Reseed.RISCV64.dataTrace, Op.accesses,
    Instruction.step, Width.store, reg_put, reg_advance, reg_write, memory_put,
    memory_advance, memory_write]
  simp (config := {decide := true}); simp only [BitVec.add_assoc, BitVec.reduceAdd, and_self]

theorem descriptor_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 86#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (writes : ∀ a ∈ descriptorTrace s, a.permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s (descriptorSites linked) (descriptorArgs s) ∧
    (descriptorArgs s).pc = linkedAddress linked + 138#64 := by
  have ordered : linearSpans 86 (descriptorSites linked) 138 := by cases linked <;> decide +kernel
  have block : ∀ site ∈ descriptorSites linked, site ∈ sites linked := by
    intro site member
    simp only [descriptorSites, List.mem_append] at member
    have h : site ∈ sites1 ∨ site ∈ sites2 linked :=
      member.imp List.mem_of_mem_drop List.mem_of_mem_take
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      ((descriptorSites linked).filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [descriptor_instructions, descriptor_trace]
    exact writes
  have path := (LinearMemory.of_trace ordered loaded x grants).replay ordered block
    (image_fits linked) (image_aligned linked) pc
  rw [descriptor_instructions] at path
  exact path

end Discv5.PacketDecode.RISCV64
