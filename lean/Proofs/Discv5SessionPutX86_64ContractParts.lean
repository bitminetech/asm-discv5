import Proofs.Discv5SessionPutX86_64FindStackPrefix
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem expected_reference : requirements.reference := by
  intro a g h stop s t events entry done
  exact (expected_completed entry done).1

theorem expected_abi : requirements.abi := by
  intro a g h stop s t events entry done
  have facts := expected_completed entry done
  exact ⟨facts.2.2.1, facts.2.2.2.1⟩

theorem expected_effects : requirements.effects := by
  intro a g h stop s t events entry done
  have facts := expected_completed entry done
  exact ⟨facts.1, facts.2.2.1, facts.2.1, facts.2.2.2.2.2.2⟩

theorem expected_publicTrace : requirements.publicTrace := by
  intro a b g1 g2 h1 h2 sa sb s u ea eb pub
  exact expected_entry_public_prefix ea eb pub

theorem expected_termination_clause : requirements.termination := by
  intro a g h stop s entry
  obtain ⟨t, events, run, pc, effect, frame, abi, size, access, progress, peer⟩ := expected_entry_complete entry
  refine ⟨t, events, ⟨run, pc⟩, size, ?_, ?_⟩
  · intro u before pre; exact (progress u before pre).1
  · intro u before pre short
    obtain ⟨_, _, _, suffix, split, rest⟩ := progress u before pre
    cases suffix with
    | nil => simp at split; subst events; omega
    | cons hd tail => cases rest with
      | next live away fetched _ => exact ⟨_, live, away, fetched⟩

theorem expected_concurrency : requirements.concurrency := by
  intro a g h stop s t events entry done peer outside u before pre byte
  obtain ⟨final, all, run, pc, effect, frame, abi, size, access, progress, commute⟩ := expected_entry_complete entry
  obtain ⟨rfl, rfl⟩ := run.finished_unique done.1 pc done.2
  have away : ¬ImageByte s.rip peer ∧ ¬ReadRegion s peer ∧
      ¬(privateStack s).Contains peer ∧ ¬(outputSlot s).Contains peer := by
    simpa [Protected, not_or] using outside
  obtain ⟨suffix, output, split, later, rel⟩ := commute u before pre peer byte away.1 away.2.1 away.2.2.1 away.2.2.2
  refine ⟨output, ?_, rel⟩
  simpa [split] using later

theorem expected_disclosure : requirements.disclosure := by
  intro a b g1 g2 h1 h2 sa sb s u x y xs ys ea eb pub da db
  have ta := expected_termination ea.termination
  have tb := expected_termination eb.termination
  obtain ⟨xa, xb, trace, ra, rb, rpa, rpb⟩ := paired_complete_trace_public ta tb ea.lower eb.lower pub
  obtain ⟨rfl, rfl⟩ := ra.finished_unique da.1 rpa da.2
  obtain ⟨rfl, rfl⟩ := rb.finished_unique db.1 rpb db.2
  have fa := expected_completed ea da
  have fb := expected_completed eb db
  refine ⟨rfl, ?_, fa.2.1, fb.2.1⟩
  exact fa.1.1.trans ((public_selected_address s u pub).trans fb.1.1.symm)

theorem expected_timing : requirements.timing := by
  intro charge a b g1 g2 h1 h2 sa sb s u x y xs ys ea eb pub da db
  have same := (expected_disclosure a b g1 g2 h1 h2 sa sb s u x y xs ys ea eb pub da db).1
  rw [same]

end Discv5.SessionPut.X86_64
