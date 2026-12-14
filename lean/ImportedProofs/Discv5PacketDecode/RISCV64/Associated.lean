import ImportedProofs.Discv5PacketDecode.RISCV64.EnvelopeGuard

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def associatedIvSites : List Site := (sites4.drop 8).take 10
def associatedIvOps : List Instruction :=
  [⟨.addi 5 24 39, 4⟩, ⟨.addi 6 19 528, 4⟩, ⟨.store .double 5 6 16, 4⟩,
   ⟨.addi 17 0 536, 4⟩, ⟨.store .double 17 6 0, 4⟩,
   ⟨.addi 17 0 24, 2⟩, ⟨.store .double 17 6 8, 4⟩,
   ⟨.addi 10 19 552, 4⟩, ⟨.add 11 0 19, 2⟩, ⟨.addi 12 0 16, 2⟩]
def associatedIvArgs (s : CPU) : CPU := run associatedIvOps s
def writeAssociated (s : CPU) : Memory :=
  ((s.mem.write64 (s.reg 19 + 544#64) (s.reg 24 + 39#64)).write64 (s.reg 19 + 528#64) 536#64).write64
    (s.reg 19 + 536#64) 24#64

theorem associated_iv_shape (s : CPU) :
    (associatedIvArgs s).reg 10 = s.reg 19 + 552#64 ∧ (associatedIvArgs s).reg 11 = s.reg 19 ∧
    (associatedIvArgs s).reg 12 = 16#64 ∧ (associatedIvArgs s).mem = writeAssociated s := by
  simp only [associatedIvArgs, associatedIvOps, writeAssociated, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.store, reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true}) [BitVec.add_assoc]

theorem associated_iv_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 280#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (count : (Access.write (s.reg 19 + 544#64) .double).permitted s.mem = true)
    (size : (Access.write (s.reg 19 + 528#64) .double).permitted s.mem = true)
    (offset : (Access.write (s.reg 19 + 536#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s associatedIvSites (associatedIvArgs s) ∧
    (associatedIvArgs s).pc = linkedAddress linked + 314#64 := by
  have order : linearSpans 280 associatedIvSites 314 := by decide +kernel
  have code : associatedIvSites.filterMap projectedInstruction = associatedIvOps := by decide +kernel
  have members : ∀ site ∈ associatedIvSites, site ∈ sites linked := by
    intro site member
    have here : site ∈ sites4 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (associatedIvSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    intro action h
    simp (config := {decide := true}) [associatedIvOps, Discv5.Reseed.RISCV64.dataTrace,
      Instruction.step, Op.accesses, reg_put, reg_advance, BitVec.add_assoc] at h
    rcases h with rfl | rfl | rfl
    · exact count
    · exact size
    · exact offset
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  exact path

def associatedDataSites : List Site := sites4.drop 19 ++ sites5.take 1
def associatedDataOps : List Instruction := [⟨.add 11 0 22, 2⟩, ⟨.addi 12 24 23, 4⟩]
def associatedDataArgs (s : CPU) : CPU := run associatedDataOps s

theorem associated_data_shape (s : CPU) :
    (associatedDataArgs s).reg 10 = s.reg 10 ∧ (associatedDataArgs s).reg 11 = s.reg 22 ∧
    (associatedDataArgs s).reg 12 = s.reg 24 + 23#64 ∧ (associatedDataArgs s).mem = s.mem := by
  simp only [associatedDataArgs, associatedDataOps, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true})
  rfl

theorem associated_data_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 318#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s associatedDataSites (associatedDataArgs s) ∧
    (associatedDataArgs s).pc = linkedAddress linked + 324#64 := by
  have order : linearSpans 318 associatedDataSites 324 := by decide +kernel
  have code : associatedDataSites.filterMap projectedInstruction = associatedDataOps := by decide +kernel
  have members : ∀ site ∈ associatedDataSites, site ∈ sites linked := by
    intro site member
    unfold associatedDataSites at member
    unfold sites
    simp only [List.mem_append] at member ⊢
    rcases member with h | h
    · have here : site ∈ sites4 := List.mem_of_mem_drop h
      tauto
    · have here : site ∈ sites5 := List.mem_of_mem_take h
      tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (associatedDataSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  exact path

def recordInitSites : List Site := (sites5.drop 2).take 7
def recordInitOps : List Instruction :=
  [⟨.addi 6 19 200, 4⟩, ⟨.store .double 0 6 16, 4⟩, ⟨.addi 17 0 324, 4⟩,
   ⟨.store .double 17 6 0, 4⟩, ⟨.addi 17 0 24, 2⟩, ⟨.store .double 17 6 8, 4⟩,
   ⟨.addi 22 22 23, 2⟩]
def recordInit (s : CPU) : CPU := run recordInitOps s
def writeEmptyRecord (s : CPU) : Memory :=
  ((s.mem.write64 (s.reg 19 + 216#64) 0#64).write64 (s.reg 19 + 200#64) 324#64).write64
    (s.reg 19 + 208#64) 24#64

theorem record_init_shape (s : CPU) : (recordInit s).reg 22 = s.reg 22 + 23#64 ∧
    (recordInit s).mem = writeEmptyRecord s := by
  simp only [recordInit, recordInitOps, writeEmptyRecord, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, Width.store, reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true}) [BitVec.add_assoc]

theorem record_init_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 328#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (count : (Access.write (s.reg 19 + 216#64) .double).permitted s.mem = true)
    (size : (Access.write (s.reg 19 + 200#64) .double).permitted s.mem = true)
    (offset : (Access.write (s.reg 19 + 208#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s recordInitSites (recordInit s) ∧
    (recordInit s).pc = linkedAddress linked + 352#64 := by
  have order : linearSpans 328 recordInitSites 352 := by decide +kernel
  have code : recordInitSites.filterMap projectedInstruction = recordInitOps := by decide +kernel
  have members : ∀ site ∈ recordInitSites, site ∈ sites linked := by
    intro site member
    have here : site ∈ sites5 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (recordInitSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    intro action h
    simp (config := {decide := true}) [recordInitOps, Discv5.Reseed.RISCV64.dataTrace,
      Instruction.step, Op.accesses, reg_put, reg_advance, BitVec.add_assoc] at h
    rcases h with rfl | rfl | rfl
    · exact count
    · exact size
    · exact offset
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  exact path

end Discv5.PacketDecode.RISCV64
