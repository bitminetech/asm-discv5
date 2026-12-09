import Requirements.Discv5CandidateInsertX86_64
import Proofs.Discv5CandidateInsertX86_64PublicCopy
import Proofs.Discv5CandidateInsertReferencePublic

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem public_candidate_ids {s t : Cpu} (pub : SamePublic s t) :
    publicCandidateIds (active s s) = publicCandidateIds (active t t) := by
  apply List.ext_getElem
  · simpa [publicCandidateIds, active_length, count] using pub.countEq
  · intro i left right
    simp only [publicCandidateIds, List.getElem_map, active_read]
    apply pub.candidates
    simpa [publicCandidateIds, active_length, count] using left

theorem public_result_bit {s t : Cpu} (pub : SamePublic s t) : (result s).1 = (result t).1 := by
  apply reference_accept_public pub.localId pub.targetId pub.incomingId
  exact public_candidate_ids pub

theorem returned {a : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry a s) (completed : Completed s t trace) : Returned s t := by
  obtain ⟨abi, frame, stable, value, activeEq⟩ := functional_universal entry completed.1 completed.2
  refine ⟨value, activeEq, ?_⟩
  intro zero
  have rejected : (result s).1 = false := by
    cases h : (result s).1 <;> simp_all
  exact rejected_lookup_unchanged entry completed.1 completed.2 rejected

theorem footprint_protected {a : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry a s) (completed : Completed s t trace) : ∀ p, Footprint trace p → Protected s p := by
  intro p ⟨e, member, footprint⟩
  have granted := universal_trace_granted entry completed.1 completed.2 e member
  rcases footprint with ⟨i, hi, rfl⟩ | ⟨addr, n, read, i, hi, rfl⟩ | ⟨addr, n, write, i, hi, rfl⟩
  · exact Or.inl (granted.1 i hi).1
  · exact Or.inr ((granted.2.1 addr n read i hi).1)
  · rcases (granted.2.2 addr n write i hi).1 with stack | table
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl stack)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (table_in_lookup entry table)))))

theorem baseline : Equal requirements := by
  constructor
  · intro a s t trace entry complete
    exact returned entry complete
  · intro a s t trace entry complete
    exact (functional_universal entry complete.1 complete.2).1
  · intro a s t trace entry complete
    exact ⟨universal_trace_granted entry complete.1 complete.2, (functional_universal entry complete.1 complete.2).2.1⟩
  · intro a s entry
    obtain ⟨t, trace, run, done, bound, native, extension, progress, unique⟩ := bounded_termination entry
    refine ⟨⟨t, trace, ⟨run, done⟩, bound, native, extension, progress, ?_⟩, ?_⟩
    · intro u other completed
      exact unique u other completed.1 completed.2
    · intro u path run
      exact prefix_bound entry run
  · constructor
    · intro a s t trace entry complete
      exact footprint_protected entry complete
    · intro a b s t u trace first second pub agreement complete
      obtain ⟨v, other, run, done, _, _, _, _, _⟩ := bounded_termination second
      have equal := universal_public_trace first second pub complete.1 complete.2 run done
      subst other
      exact ⟨v, ⟨run, done⟩, returned second ⟨run, done⟩,
        (functional_universal second run done).2.1⟩
  · intro a b s t u v x y first second pub left right
    exact universal_public_trace first second pub left.1 left.2 right.1 right.2
  · intro a b s t u v x y first second pub left right
    obtain ⟨_, frameA, _, valueA, _⟩ := functional_universal first left.1 left.2
    obtain ⟨_, frameB, _, valueB, _⟩ := functional_universal second right.1 right.2
    refine ⟨universal_public_trace first second pub left.1 left.2 right.1 right.2, ?_, frameA, frameB⟩
    rw [valueA, valueB, public_result_bit pub]
  · intro latency a b s t u v x y first second pub left right
    rw [universal_public_trace first second pub left.1 left.2 right.1 right.2]
  · intro a s t trace entry complete
    have fact := functional_universal entry complete.1 complete.2
    exact ⟨fact.2.1, fact.2.2.1⟩

#print axioms Discv5.CandidateInsert.X86_64.baseline
end Discv5.CandidateInsert.X86_64

namespace X86_64.discv5_candidate_insert
 theorem equal : Discv5.Baseline.Equal Discv5.CandidateInsert.X86_64.requirements :=
  Discv5.CandidateInsert.X86_64.baseline
#print axioms X86_64.discv5_candidate_insert.equal
end X86_64.discv5_candidate_insert
