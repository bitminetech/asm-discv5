import Equal.Discv5ByteEqualARM64
import Proofs.Discv5ChallengeFindARM64Public
import Proofs.Discv5ChallengeFindARM64Safety

namespace ARM64.discv5_challenge_find

open Discv5.ChallengeFind.ARM64 Discv5.Baseline

set_option maxRecDepth 5000

theorem equal : Equal requirements where
  reference := by
    intro s t trace entry completed
    exact (verified_completed ARM64.discv5_equal.equal entry completed).1.result
  abi := by
    intro s t trace entry completed
    exact (verified_completed ARM64.discv5_equal.equal entry completed).1.abi
  memorySafety := by
    intro s t trace entry completed
    obtain ⟨verified, exactTrace⟩ := verified_completed ARM64.discv5_equal.equal entry completed
    refine ⟨?_, verified.memoryFrame entry⟩
    intro e member
    rw [exactTrace] at member
    exact trace_granted entry member
  termination := by
    intro s entry
    obtain ⟨t, run⟩ := verified ARM64.discv5_equal.equal entry
    refine ⟨t, fullTrace s, run.completed, trace_bound s, run.completed.1.native, ?_, ?_⟩
    · intro other path returned
      exact native_unique run.completed.1 run.completed.2.1 path returned
    · intro mid events path
      obtain ⟨tail, order, _⟩ := run.completed.1.prefix run.completed.2.1 path
      have maxLen := trace_bound s
      rw [order, List.length_append] at maxLen
      omega
  concurrency := by
    constructor
    · intro s t trace peer entry completed outside event listed
      have fixed := (verified_completed ARM64.discv5_equal.equal entry completed).2
      rw [fixed] at listed
      have grant := trace_granted entry listed
      exact ⟨fun i inside eq => outside (Or.inl (eq ▸ grant.1 i inside)),
        fun a w signature i inside eq => outside (Or.inr (eq ▸ (grant.2.2.1 a w signature).2 i inside)),
        fun a w signature i inside eq => by
          have own := (grant.2.2.2 a w signature).2 i inside
          rcases own with stack | sent
          · exact outside (.inr (.inr (.inr (.inr (.inr (.inl (eq ▸ stack)))))))
          · obtain ⟨j, listed, field⟩ := sent
            exact outside (.inr (.inr (.inr (.inl (eq ▸ sent_inside_table entry listed field)))))⟩
    · intro s t trace other entry completed stable peerEntry
      let peer := {s with mem := other}
      have publicInput := peer_public entry other stable
      obtain ⟨run, sameTrace⟩ := verified_completed ARM64.discv5_equal.equal entry completed
      obtain ⟨endPeer, peerRun⟩ := verified ARM64.discv5_equal.equal peerEntry
      have events : trace = fullTrace peer := sameTrace.trans (public_trace publicInput)
      refine ⟨endPeer, events.symm ▸ peerRun.completed, ?_, ?_⟩
      · exact (peerRun.result.trans (public_result publicInput).symm).trans run.result.symm
      · intro a outside
        apply (peerRun.memoryFrame peerEntry).1
        intro changed
        apply outside
        change WriteRegion peer a at changed
        rcases changed with stack | sent
        · exact .inl stack
        · obtain ⟨i, hi, written⟩ := sent
          have tableEq : table s = table peer := publicInput.tableAddress
          unfold sentLoan sentAddress at written
          rw [← tableEq] at written
          exact .inr ⟨i, hi, written⟩
  publicTrace := by
    intro s u t v x y se ue pub sx uy
    exact ⟨((verified_completed ARM64.discv5_equal.equal se sx).2.trans (public_trace pub)).trans (verified_completed ARM64.discv5_equal.equal ue uy).2.symm,
      sx.2.1.trans (pub.link.trans uy.2.1.symm)⟩
  disclosure := by
    intro s u t v x y se ue pub sx uy
    exact ((verified_completed ARM64.discv5_equal.equal se sx).1.result.trans (public_result pub)).trans (verified_completed ARM64.discv5_equal.equal ue uy).1.result.symm
  timing := by
    intro period s u t v x y se ue pub sx uy
    apply congrArg (cost period)
    exact ((verified_completed ARM64.discv5_equal.equal se sx).2.trans (public_trace pub)).trans (verified_completed ARM64.discv5_equal.equal ue uy).2.symm
  effects := by
    refine ⟨?_, ?_, fun _ _ => rfl⟩
    · exact List.all_eq_true.mp (by decide +kernel)
    · exact List.all_eq_true.mp (by decide +kernel)

end ARM64.discv5_challenge_find
