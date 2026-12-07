import Equal.Discv5ByteEqualRISCV64
import Proofs.Discv5ChallengeFindRISCV64Public
import Proofs.Discv5ChallengeFindRISCV64Safety

namespace RISCV64.discv5_challenge_find

open LeanRV64D
open Discv5.ChallengeFind.RISCV64 Discv5.Baseline

set_option maxRecDepth 4096

theorem equal : Equal requirements where
  reference := by
    intro p s t base trace entry completed
    have run := (verified_completed RISCV64.discv5_equal.equal entry completed).1
    exact ⟨run.result, run.cleared⟩
  abi := by
    intro p s t base trace entry completed
    exact (verified_completed RISCV64.discv5_equal.equal entry completed).1.abi
  memorySafety := by
    intro p s t base trace entry completed
    obtain ⟨verified, exactTrace⟩ := verified_completed RISCV64.discv5_equal.equal entry completed
    refine ⟨?_, verified.frame.outside⟩
    intro e member
    rw [exactTrace] at member
    exact trace_granted entry member
  termination := by
    intro p s base entry
    obtain ⟨t, run⟩ := verified RISCV64.discv5_equal.equal entry
    refine ⟨t, fullTrace p s base, run.completed, trace_bound p s base, ?_, ?_⟩
    · intro other events path
      exact path.1.unique entry run.completed.1 path.2 run.completed.2
    · intro mid events path
      obtain ⟨tail, order, _⟩ := run.completed.1.prefix entry run.completed.2 path
      rw [order, List.length_append]
      omega
  concurrency := by
    constructor
    · intro p s t base trace peer entry completed _ outside event listed
      rw [(verified_completed RISCV64.discv5_equal.equal entry completed).2] at listed
      have grant := trace_granted entry listed
      exact ⟨fun f member i inside eq => outside ⟨_, .inl ((grant.1 f member).2 i inside).1, eq⟩,
        fun a w signature i inside eq => outside ⟨_, .inr ((grant.2.1 a w signature i inside).1.imp id Or.inl), eq⟩,
        fun a w signature i inside eq => outside ⟨_, .inr (.inr (grant.2.2 a w signature i inside).1), eq⟩⟩
    · intro p s t trace base other entry completed stable peerEntry
      let peer := {s with mem := other}
      have publicInput : PublicEq p p s peer := peer_public entry peer stable rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨run, sameTrace⟩ := verified_completed RISCV64.discv5_equal.equal entry completed
      obtain ⟨endPeer, peerRun⟩ := verified RISCV64.discv5_equal.equal peerEntry
      have events : trace = fullTrace p peer base := sameTrace.trans (public_trace publicInput base)
      have finishedPeer : Completed base peer endPeer trace := by
        rw [events]
        exact peerRun.completed
      have sameResult : endPeer.regs.get? .x10 = t.regs.get? .x10 :=
        peerRun.result.trans ((congrArg some (public_result publicInput).symm).trans run.result.symm)
      refine ⟨endPeer, finishedPeer, sameResult, ?_⟩
      intro phys outside
      have ownedSame : OwnedPhysical p peer phys ↔ OwnedPhysical p s phys := by
        unfold OwnedPhysical Written
        have sameTable : table p peer = table p s := publicInput.table.symm
        simp only [sentLoan, sentAddress, sameTable, show stack peer = stack s from rfl]
      exact peerRun.frame.outside phys (fun h => outside (ownedSame.mp h))
  publicTrace := by
    intro p q s u t v base x y se ue pub sx uy
    exact ⟨((verified_completed RISCV64.discv5_equal.equal se sx).2.trans (public_trace pub base)).trans
      (verified_completed RISCV64.discv5_equal.equal ue uy).2.symm,
      sx.2.trans ((congrArg some pub.link).trans uy.2.symm)⟩
  disclosure := by
    intro p q s u t v base x y se ue pub sx uy
    exact ((verified_completed RISCV64.discv5_equal.equal se sx).1.result.trans
      (congrArg some (public_result pub))).trans (verified_completed RISCV64.discv5_equal.equal ue uy).1.result.symm
  timing := by
    intro period p q s u t v base x y se ue pub sx uy
    apply congrArg (cost period)
    exact ((verified_completed RISCV64.discv5_equal.equal se sx).2.trans (public_trace pub base)).trans
      (verified_completed RISCV64.discv5_equal.equal ue uy).2.symm
  effects := by
    refine ⟨List.all_eq_true.mp (by decide +kernel), List.all_eq_true.mp (by decide +kernel), ?_⟩
    intro p s t base trace entry completed
    have state := (verified_completed RISCV64.discv5_equal.equal entry completed).1.frame.stable.1
    exact ⟨state.tags, state.effects⟩

end RISCV64.discv5_challenge_find
