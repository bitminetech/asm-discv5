import Proofs.Discv5ShellSendX86_64LinuxCommute

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister)

set_option maxRecDepth 4000

theorem prove : Equal requirements where
  reference := by
    intro g table socket action c s t trace effects initial ready run
    exact ⟨_, (complete initial ready run).reference⟩
  abi := by
    intro g table socket action c s t trace effects initial ready run
    have result := (complete initial ready run).returned
    refine ⟨result.live, result.rip, result.stack, ?_, run.1.ambient⟩
    intro r admissible
    simp only [List.mem_cons, List.not_mem_nil, or_false] at admissible
    rcases admissible with rfl | rfl | rfl | rfl | rfl | rfl
    · exact result.registers 0 (by decide)
    · exact result.registers 1 (by decide)
    · exact result.registers 2 (by decide)
    · exact result.registers 3 (by decide)
    · exact result.registers 4 (by decide)
    · exact result.registers 5 (by decide)
  memorySafety := by
    intro g table socket action c s t trace effects initial ready run
    have result := complete initial ready run
    exact ⟨grants_of_form initial result.form, result.returned.frame⟩
  termination := by
    intro g table socket action c s initial ready
    obtain ⟨t, trace, effects, result⟩ := execute initial c ready
    refine ⟨t, trace, effects, result.finished, result.budget, fun _ _ _ => result.finished.unique, ?_⟩
    intro mid before observed pre
    have away : childBase s.rip ≠ continuation s := by
      intro same
      apply initial.returnOutside.2
      have inside := Discv5.Bucket.X86_64.offset_in initial.childCodeValid (show 0 < (childText s.rip).size by change 0 < 135; decide)
      rw [← same]
      change (childText s.rip).Contains (childBase s.rip + 0#64) at inside
      simpa only [BitVec.add_zero] using inside
    exact Nat.le_trans (pre.bounded result.finished away) result.budget
  concurrency := concurrency_proof
  publicTrace := by
    intro g h table nextTable socket other action next c d s u t v trace evs effects otherEffects
      left right ready readyNext pub run again
    exact public_trace left right ready readyNext pub
      (complete left ready run).form (complete right readyNext again).form
  disclosure := by
    intro g h table nextTable socket other action next c d s u t v trace evs effects otherEffects
      left right ready readyNext pub run again
    have a := complete left ready run
    have b := complete right readyNext again
    exact ⟨a.returned.result.trans b.returned.result.symm, _, a.reference.1,
      (event_public pub).symm ▸ b.reference.1, a.returned.frame, b.returned.frame⟩
  timing := by
    intro cost g h table nextTable socket other action next c d s u t v trace evs effects otherEffects
      left right ready readyNext pub run again
    rw [public_trace left right ready readyNext pub
      (complete left ready run).form (complete right readyNext again).form]
  effects := by
    intro g table socket action c s t trace effects initial ready run
    exact delivered initial (complete initial ready run)

end Discv5.ShellSend.X86_64.Linux
