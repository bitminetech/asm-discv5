import Equal.Discv5ByteEqualRISCV64
import Proofs.Discv5CandidateFindRISCV64BoundaryProof
import Proofs.Discv5CandidateFindRISCV64Safety
import Proofs.Discv5CandidateFindRISCV64Reference

open Discv5.CandidateFind.RISCV64

theorem RISCV64.discv5_candidate_find.equal : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ _ _ h r => (post RISCV64.discv5_equal.equal h r).2.2.2
  abi := fun _ _ _ _ _ h r => (post RISCV64.discv5_equal.equal h r).2.1
  memorySafety := by
    intro p s base t trace entry complete
    obtain ⟨canonical, _, frame, _⟩ := post RISCV64.discv5_equal.equal entry complete
    exact ⟨canonical.symm ▸ whole_grant entry, frame⟩
  termination := by
    intro p s base entry
    obtain ⟨t, run, _, returned, _, _, _⟩ := run_call RISCV64.discv5_equal.equal entry
    have limit := whole_bound entry
    exact ⟨⟨t, wholeTrace p s base, ⟨run, returned⟩, limit⟩,
      fun _ _ path => Nat.le_trans (Replay.match_prefix entry run returned path).1 limit⟩
  concurrency := by
    intro p q s u base t trace first second pub _ complete
    obtain ⟨v, replay, frame, returned, _, _, value⟩ := run_call RISCV64.discv5_equal.equal second
    have same := (post RISCV64.discv5_equal.equal first complete).1.trans (trace_public pub base)
    exact ⟨v, ⟨same.symm ▸ replay, returned⟩, value, frame.outside⟩
  publicTrace := by
    intro p q s u base t v x y first second pub left right
    exact (post RISCV64.discv5_equal.equal first left).1.trans
      ((trace_public pub base).trans (post RISCV64.discv5_equal.equal second right).1.symm)
  disclosure := by
    intro p q s u base t v x y first second pub left right
    obtain ⟨l, lAbi, lFrame, lValue⟩ := post RISCV64.discv5_equal.equal first left
    obtain ⟨r, rAbi, rFrame, rValue⟩ := post RISCV64.discv5_equal.equal second right
    exact ⟨l.trans ((trace_public pub base).trans r.symm), lAbi.1.trans ((congrArg some pub.2.2.2.2.1).trans rAbi.1.symm),
      lValue.trans ((congrArg some (result_public pub)).trans rValue.symm), lFrame, rFrame⟩
  timing := by
    intro model p q s u base t v x y first second pub left right
    exact congrArg (cost model) ((post RISCV64.discv5_equal.equal first left).1.trans
      ((trace_public pub base).trans (post RISCV64.discv5_equal.equal second right).1.symm))
  effects := by
    intro p s base t trace entry complete
    obtain ⟨_, abi, frame, _⟩ := post RISCV64.discv5_equal.equal entry complete
    exact ⟨abi.2.2.2, frame⟩
