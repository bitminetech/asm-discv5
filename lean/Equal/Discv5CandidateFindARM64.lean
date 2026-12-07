import Equal.Discv5ByteEqualARM64
import Proofs.Discv5CandidateFindARM64Public
import Proofs.Discv5CandidateFindARM64Safety

open Arm64 Discv5.CandidateFind.ARM64

theorem ARM64.discv5_candidate_find.equal : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ entry complete => (post ARM64.discv5_equal.equal entry complete).2.2
  abi := fun _ _ _ entry complete => abi_post (post ARM64.discv5_equal.equal entry complete).2.1
  memorySafety := by
    intro s t trace entry complete
    obtain ⟨canonical, restored, _⟩ := post ARM64.discv5_equal.equal entry complete
    exact ⟨canonical.symm ▸ whole_grant entry, outside_post entry restored, perm_post restored⟩
  termination := by
    intro s entry
    obtain ⟨t, replay, restored, _⟩ := run_call ARM64.discv5_equal.equal entry
    have limit := whole_bound entry
    exact ⟨⟨t, wholeTrace s, ⟨replay, restored.returnPC⟩, limit⟩,
      fun _ _ path => Nat.le_trans (match_prefix replay restored.returnPC path).1 limit⟩
  concurrency := by
    intro s t u trace first second pub _ complete
    obtain ⟨v, replay, restored, returned⟩ := run_call ARM64.discv5_equal.equal second
    have same := (post ARM64.discv5_equal.equal first complete).1.trans (trace_public pub)
    exact ⟨v, ⟨same.symm ▸ replay, restored.returnPC⟩, returned, outside_post second restored⟩
  publicTrace := by
    intro a b af bf x y first second pub left right
    exact (post ARM64.discv5_equal.equal first left).1.trans ((trace_public pub).trans (post ARM64.discv5_equal.equal second right).1.symm)
  disclosure := by
    intro a b af bf x y first second pub left right
    obtain ⟨xa, aframe, av⟩ := post ARM64.discv5_equal.equal first left
    obtain ⟨yb, bframe, bv⟩ := post ARM64.discv5_equal.equal second right
    exact ⟨xa.trans ((trace_public pub).trans yb.symm),
      av.trans ((result_public pub).trans bv.symm), outside_post first aframe, outside_post second bframe⟩
  timing := by
    intro model a b af bf x y first second pub left right
    exact congrArg (cost model) ((post ARM64.discv5_equal.equal first left).1.trans ((trace_public pub).trans (post ARM64.discv5_equal.equal second right).1.symm))
  effects := by
    intro s t trace entry complete
    obtain ⟨_, restored, _⟩ := post ARM64.discv5_equal.equal entry complete
    have entropy := congrArg State.oracleIdx restored.preserved.ambient
    have effects := congrArg State.trace restored.preserved.ambient
    exact ⟨outside_post entry restored, entropy, effects⟩
