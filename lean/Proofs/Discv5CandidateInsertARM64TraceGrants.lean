import Proofs.Discv5CandidateInsertARM64LocalGrants
import Proofs.Discv5CandidateInsertARM64FindGrants
import Proofs.Discv5CandidateInsertARM64OrderGrants

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem trace_grants {s : State} (equal : Discv5.Requirements.ByteEqual.ARM64.Expected)
    (find : CheckedFind) (entry : Entry s) : GrantedTrace s (canonicalTrace s) := by
  obtain ⟨_, _, ready⟩ := prepare entry
  unfold canonicalTrace
  apply ((prepare_grants entry).append (local_check_grants equal entry ready)).append
  by_cases ownNode : isLocal s = true
  · rw [if_pos ownNode]
    exact .cons (grant_event entry 15) (rejection_grants entry)
  · rw [if_neg ownNode]
    obtain ⟨t, _, comparison⟩ := call_local_compare equal entry ready
    have noMatch : t.readReg64 .x0 = 0#64 := by
      rw [compared_reference entry comparison]
      have none : identifier s.mem (localId s) ≠ identifier s.mem (node s) := by
        intro same
        apply ownNode
        simp [isLocal, same]
      rw [if_neg none]
      rfl
    obtain ⟨_, _, lookup⟩ := prepare_find entry ready comparison noMatch
    have setup : GrantedTrace s (enterFindTrace s) :=
      .cons (grant_event entry 15) (.cons (grant_event entry 16) (.cons (grant_event entry 17) (by simp [GrantedTrace])))
    apply (setup.append (find_grants equal find entry lookup)).append
    split
    · exact .cons (grant_event entry 19) (rejection_grants entry)
    · exact order_tail_grants entry

end Discv5.CandidateInsert.ARM64
