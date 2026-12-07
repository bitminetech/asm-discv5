import Equal.Discv5ByteEqualX86_64
import Proofs.Discv5CandidateFindX86_64Public
import Proofs.Discv5CandidateFindX86_64Safety

open X86 Discv5.CandidateFind.X86_64

theorem X86_64.discv5_candidate_find.equal : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ _ entry complete => (post X86_64.discv5_equal.equal entry complete).2.2.2.2
  abi := fun _ _ _ _ entry complete => (post X86_64.discv5_equal.equal entry complete).2.1
  memorySafety := by
    intro a s t trace entry complete
    obtain ⟨canonical, _, frame, _, _⟩ := post X86_64.discv5_equal.equal entry complete
    exact ⟨canonical.symm ▸ whole_grant entry, frame⟩
  termination := by
    intro a s entry
    obtain ⟨t, replay, restored, _, _, _⟩ := run_call X86_64.discv5_equal.equal entry
    have limit := whole_bound entry
    exact ⟨⟨t, wholeTrace s, ⟨replay, restored.1⟩, limit⟩,
      fun _ _ path => Nat.le_trans (match_prefix replay restored.1 path).1 limit⟩
  concurrency := by
    intro a b s t u trace first second pub _ complete
    obtain ⟨v, replay, restored, frame, _, returned⟩ := run_call X86_64.discv5_equal.equal second
    have same := (post X86_64.discv5_equal.equal first complete).1.trans (trace_public pub)
    exact ⟨v, ⟨same.symm ▸ replay, restored.1⟩, returned, frame⟩
  publicTrace := by
    intro _ _ s t u v x y first second pub left right
    exact (post X86_64.discv5_equal.equal first left).1.trans
      ((trace_public pub).trans (post X86_64.discv5_equal.equal second right).1.symm)
  disclosure := by
    intro _ _ s t u v x y first second pub left right
    obtain ⟨xa, _, aframe, _, av⟩ := post X86_64.discv5_equal.equal first left
    obtain ⟨yb, _, bframe, _, bv⟩ := post X86_64.discv5_equal.equal second right
    exact ⟨xa.trans ((trace_public pub).trans yb.symm),
      av.trans ((result_public pub).trans bv.symm), aframe, bframe⟩
  timing := by
    intro model _ _ s t u v x y first second pub left right
    exact congrArg (cost model) ((post X86_64.discv5_equal.equal first left).1.trans
      ((trace_public pub).trans (post X86_64.discv5_equal.equal second right).1.symm))
  effects := by
    intro _ s t trace entry complete
    obtain ⟨_, _, frame, state, _⟩ := post X86_64.discv5_equal.equal entry complete
    exact ⟨frame, state⟩
