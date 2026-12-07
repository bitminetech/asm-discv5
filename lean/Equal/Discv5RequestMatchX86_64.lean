import Equal.Discv5ByteEqualX86_64
import Proofs.Discv5RequestMatchX86_64Public
import Proofs.Discv5RequestMatchX86_64Safety

namespace X86_64.discv5_request_match

open Discv5.RequestMatch.X86_64 Discv5.Baseline

theorem equal : Equal requirements where
  reference := by
    intro a s t trace entry completed
    exact (verified_completed X86_64.discv5_equal.equal entry completed).1.result
  abi := by
    intro a s t trace entry completed
    exact (verified_completed X86_64.discv5_equal.equal entry completed).1.abi
  memorySafety := by
    intro a s t trace entry completed
    obtain ⟨verified, exactTrace⟩ := verified_completed X86_64.discv5_equal.equal entry completed
    refine ⟨?_, verified.frame⟩
    intro e member
    rw [exactTrace] at member
    exact trace_granted entry member
  termination := by
    intro a s entry
    obtain ⟨t, run⟩ := verified X86_64.discv5_equal.equal entry
    refine ⟨t, fullTrace s, run.completed, trace_bound s, ?_, ?_⟩
    · intro other events path
      exact path.1.unique run.completed.1 path.2 run.completed.2
    · intro mid events path
      obtain ⟨tail, order, _⟩ := run.completed.1.prefix run.completed.2 path
      rw [order, List.length_append]
      omega
  concurrency := by
    constructor
    · intro a s t trace peer entry completed outside event listed
      rw [(verified_completed X86_64.discv5_equal.equal entry completed).2] at listed
      have grant := trace_granted entry listed
      exact ⟨fun i inside eq => outside (Or.inl (eq ▸ (grant.1 i inside).1)),
        fun p w signature i inside eq => outside (Or.inr (eq ▸ (grant.2.1 p w signature i inside).1)),
        fun p w signature i inside eq =>
          outside (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq ▸ (grant.2.2 p w signature i inside).1)))))))⟩
    · intro a s t trace other entry completed stable peerEntry
      let peer := {s with mem := other}
      have publicInput := peer_public entry other stable
      obtain ⟨run, sameTrace⟩ := verified_completed X86_64.discv5_equal.equal entry completed
      obtain ⟨endPeer, peerRun⟩ := verified X86_64.discv5_equal.equal peerEntry
      have events : trace = fullTrace peer := sameTrace.trans (public_trace publicInput)
      exact ⟨endPeer, events.symm ▸ peerRun.completed,
        (peerRun.result.trans (public_result publicInput).symm).trans run.result.symm, peerRun.frame⟩
  publicTrace := by
    intro a b s u t v x y se ue pub sx uy
    exact ⟨((verified_completed X86_64.discv5_equal.equal se sx).2.trans (public_trace pub)).trans
      (verified_completed X86_64.discv5_equal.equal ue uy).2.symm,
      sx.2.trans (pub.link.trans uy.2.symm)⟩
  disclosure := by
    intro a b s u t v x y se ue pub sx uy
    exact ((verified_completed X86_64.discv5_equal.equal se sx).1.result.trans (public_result pub)).trans
      (verified_completed X86_64.discv5_equal.equal ue uy).1.result.symm
  timing := by
    intro period a b s u t v x y se ue pub sx uy
    apply congrArg (cost period)
    exact ((verified_completed X86_64.discv5_equal.equal se sx).2.trans (public_trace pub)).trans
      (verified_completed X86_64.discv5_equal.equal ue uy).2.symm
  effects := ⟨List.all_eq_true.mp (by decide +kernel), List.all_eq_true.mp (by decide +kernel)⟩

end X86_64.discv5_request_match
