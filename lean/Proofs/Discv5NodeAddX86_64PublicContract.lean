import Proofs.Discv5NodeAddX86_64PublicCount
import Proofs.Discv5NodeAddX86_64ContractProgress

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem public_completed_events {ga gb : Grants} {a b ta tb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {ea eb : List Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (doneA : Completed a ta ea) (doneB : Completed b tb eb) : ea = eb := by
  by_cases reject : (Discv5.ENREndpoint.reference (inputFields a)).1 = 0#64
  · exact rejected_public_completion entryA entryB same doneA doneB reject
  · have acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64 := by
      rwa [← public_endpoint_agrees entryA entryB same]
    obtain ⟨ua, ub, na, nb, sa, sb, shared, runA, runB, equalA, equalB, startA, startB, equalRax⟩ :=
      public_equal_phase entryA entryB same reject
    by_cases identity : na.regs.rax = 0#64
    · have differentB : nb.regs.rax = 0#64 := equalRax.symm.trans identity
      obtain ⟨fa, fb, _, _, findTrace, findA, findB, findPathA, findPathB, _⟩ :=
        public_find_phase entryA entryB same runA runB equalA equalB identity differentB
      have beforeA := startA.append findPathA
      have beforeB := startB.append findPathB
      have selection := public_find_agrees same
      cases selectedA : findIndex a left with
      | none =>
        have selectedB : findIndex b right = none := selection.symm.trans selectedA
        obtain ⟨ra, rb, tail, tailA, tailB, returnedA, returnedB⟩ :=
          public_absent_phase entryA entryB same runA runB equalA equalB findA findB selectedA selectedB reject acceptedB
        exact ((doneA.1.completed_unique (beforeA.append tailA) doneA.2 returnedA).2).trans
          ((doneB.1.completed_unique (beforeB.append tailB) doneB.2 returnedB).2).symm
      | some i =>
        have selectedB : findIndex b right = some i := selection.symm.trans selectedA
        obtain ⟨ra, rb, tail, tailA, tailB, returnedA, returnedB⟩ :=
          public_known_phase entryA entryB same runA runB equalA equalB findA findB selectedA selectedB reject acceptedB
        exact ((doneA.1.completed_unique (beforeA.append tailA) doneA.2 returnedA).2).trans
          ((doneB.1.completed_unique (beforeB.append tailB) doneB.2 returnedB).2).symm
    · exact self_public_completion entryA entryB same runA runB equalA equalB startA startB identity
        (fun zero => identity (equalRax.trans zero)) doneA doneB

theorem native_public_trace_equal : requirements.publicTrace := by
  intro ga gb a b left right ua ub ea eb entryA entryB same beforeA beforeB sameLength
  obtain ⟨ra, allA, completeA, _, _⟩ := native_termination_equal ga a left entryA
  obtain ⟨rb, allB, completeB, _, _⟩ := native_termination_equal gb b right entryB
  obtain ⟨suffixA, splitA, _⟩ := beforeA.completion_suffix completeA.1 completeA.2
  obtain ⟨suffixB, splitB, _⟩ := beforeB.completion_suffix completeB.1 completeB.2
  have whole := public_completed_events entryA entryB same completeA completeB
  have takeA : allA.take ea.length = ea := by
    rw [splitA, List.take_append_of_le_length (Nat.le_refl _)]
    simp
  have takeB : allB.take eb.length = eb := by
    rw [splitB, List.take_append_of_le_length (Nat.le_refl _)]
    simp
  rw [← takeA, ← takeB, whole, sameLength]

theorem native_timing_equal : requirements.timing := by
  intro charge ga gb a b left right ta tb ea eb entryA entryB same doneA doneB
  rw [public_completed_events entryA entryB same doneA doneB]

end Discv5.NodeAdd.X86_64
