import Proofs.Discv5NodeAddRISCV64SafetyContract
import Proofs.Discv5NodeAddRISCV64Functional
import Proofs.Discv5NodeAddRISCV64NativeEvent
import Proofs.Discv5NodeAddRISCV64PublicReference
import Requirements.Discv5NodeAddRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def CountPlatform (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ t, Frame p s t → t.regs.get? .x10 = some (scratchBase s) → CountEnvironment p t base

theorem count_platform {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) : CountPlatform p s base := by
  intro t frame ctx
  obtain ⟨scratchLoan,tableLoan,_⟩ := count_child_table entry frame ctx
  exact count_environment entry frame scratchLoan tableLoan

theorem functional_postcondition {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {trace : List Discv5.Bucket.RISCV64.Access}
    (entry : Entry p s base enr) (run : Completed base s t trace)
    (fits : FitsPlatform p s base) (count : CountPlatform p s base) :
    let decision := reference (tableView p s) (decodedRecord p s enr)
    Frame p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      t.regs.get? .x10 = some (decisionPointer p s decision) ∧ decisionMemory p s t enr decision := by
  obtain ⟨u,_,checked,_,frame,sp,saved,value,memory,_⟩ := functional_replay entry fits count
  have agree := (run.1.same_completion checked.1 run.2 checked.2).1
  subst t
  exact ⟨frame,sp,saved,value,memory⟩

theorem functional_reference
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base) :
    requirements.reference := by
  intro p s base t enr events entry run
  let decision := reference (tableView p s) (decodedRecord p s enr)
  obtain ⟨_,_,_,value,memory⟩ := functional_postcondition entry run (fits p s base enr entry) (count p s base enr entry)
  refine ⟨value,?_,?_,?_⟩
  · intro i marker bucket ep install
    change decision = .install i marker bucket ep at install
    change decisionMemory p s t enr decision at memory
    rw [install] at memory
    exact memory
  · intro i ep refresh
    change decision = .refresh i ep at refresh
    change decisionMemory p s t enr decision at memory
    rw [refresh] at memory
    exact memory
  · intro unchanged
    change decisionMemory p s t enr decision at memory
    change decision = .omit ∨ ∃ i, decision = .retain i at unchanged
    rcases unchanged with omitted | ⟨i,retain⟩
    · rw [omitted] at memory
      exact memory
    · rw [retain] at memory
      exact memory

theorem functional_abi
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base) :
    requirements.abi := by
  intro p s base t enr events entry run
  obtain ⟨frame,sp,saved,_,_⟩ := functional_postcondition entry run (fits p s base enr entry) (count p s base enr entry)
  exact ⟨run.2,sp,saved,frame.1.1⟩

theorem functional_disclosure
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base) :
    requirements.disclosure := by
  intro p q a b base left right ta tb ea eb leftEntry rightEntry same leftRun rightRun
  obtain ⟨_,_,_,valueA,_⟩ := functional_postcondition leftEntry leftRun (fits p a base left leftEntry)
    (count p a base left leftEntry)
  obtain ⟨_,_,_,valueB,_⟩ := functional_postcondition rightEntry rightRun (fits q b base right rightEntry)
    (count q b base right rightEntry)
  rw [valueA,valueB,public_reference_agrees same,public_pointer_agrees same]

theorem functional_termination
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base) :
    requirements.termination := by
  intro p s base enr entry
  obtain ⟨t,events,checked,length,_⟩ := functional_replay entry (fits p s base enr entry) (count p s base enr entry)
  refine ⟨t,events,checked,length,?_⟩
  intro u pre part
  obtain ⟨post,replay,same⟩ := checked.1.completion_suffix part checked.2
  exact ⟨post,same,replay⟩

theorem functional_certificates
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base)
    (evidence : FitsTraceEvidence) : CertifiedPeerPrefixes := by
  intro p s base enr entry
  obtain ⟨t, trace, checked, _, _, _, _, _, _, certificate⟩ :=
    functional_replay entry (fits p s base enr entry) (count p s base enr entry)
  exact ⟨t, trace, (certificate evidence).1, (certificate evidence).2, checked.2⟩

theorem functional_safety
    (fits : ∀ p s base enr, Entry p s base enr → FitsPlatform p s base)
    (count : ∀ p s base enr, Entry p s base enr → CountPlatform p s base)
    (evidence : FitsTraceEvidence) : CertifiedPrefixes := by
  intro p s base enr entry
  obtain ⟨t, trace, safe, _, returned⟩ := functional_certificates fits count evidence p s base enr entry
  exact ⟨t, trace, safe, returned⟩

end Discv5.NodeAdd.RISCV64
