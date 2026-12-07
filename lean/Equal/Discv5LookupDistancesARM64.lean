import Proofs.Discv5LookupDistancesARM64Public
import Equal.Discv5LogDistanceARM64

namespace ARM64.discv5_lookup_distances

open Arm64 Discv5.Baseline Discv5.LookupDistances.ARM64

theorem equal : Equal requirements where
  reference s t trace entry run := (execution_of_completed ARM64.discv5_log_distance.equal entry run).result
  abi s t trace entry run := by
    have w := execution_of_completed ARM64.discv5_log_distance.equal entry run
    exact ⟨w.completed.2, w.sp, w.running, w.regs, w.ambient⟩
  memorySafety s t trace entry run := by
    have w := execution_of_completed ARM64.discv5_log_distance.equal entry run
    exact ⟨grants_for_execution ARM64.discv5_log_distance.equal entry w,
      fun _ outside => final_cells entry w outside, final_perms w⟩
  termination s entry := by
    obtain ⟨t, trace, w⟩ := execute ARM64.discv5_log_distance.equal entry
    refine ⟨t, trace, w.completed, w.bound, first_return w.completed.1, ?_⟩
    intro other alternate returned
    exact first_return_unique alternate (first_return w.completed.1) returned w.completed.2
  concurrency := by
    constructor
    · intro s t trace writes entry run peer event member
      have w := execution_of_completed ARM64.discv5_log_distance.equal entry run
      exact peer_writes writes peer (grants_for_execution ARM64.discv5_log_distance.equal entry w event member)
    · intro s t trace other entry run stable otherEntry
      have w := execution_of_completed ARM64.discv5_log_distance.equal entry run
      obtain ⟨peer, peerTrace, peerRun⟩ := execute ARM64.discv5_log_distance.equal otherEntry
      have shared := peer_public entry stable
      have same := public_trace ARM64.discv5_log_distance.equal entry otherEntry shared w peerRun
      refine ⟨peer, same.symm ▸ peerRun.completed, (public_output shared w peerRun).symm, ?_⟩
      intro a outside
      exact final_cells otherEntry peerRun outside
  publicTrace s u t v x y e₁ e₂ shared a b :=
    public_trace ARM64.discv5_log_distance.equal e₁ e₂ shared
      (execution_of_completed ARM64.discv5_log_distance.equal e₁ a)
      (execution_of_completed ARM64.discv5_log_distance.equal e₂ b)
  disclosure s u t v x y e₁ e₂ shared a b := by
    have wa := execution_of_completed ARM64.discv5_log_distance.equal e₁ a
    have wb := execution_of_completed ARM64.discv5_log_distance.equal e₂ b
    exact ⟨public_trace ARM64.discv5_log_distance.equal e₁ e₂ shared wa wb,
      a.2.trans (shared.2.2.1.trans b.2.symm), public_output shared wa wb⟩
  timing cost s u t v x y e₁ e₂ shared a b := by
    have same := public_trace ARM64.discv5_log_distance.equal e₁ e₂ shared
      (execution_of_completed ARM64.discv5_log_distance.equal e₁ a)
      (execution_of_completed ARM64.discv5_log_distance.equal e₂ b)
    exact congrArg (traceCost cost) same
  effects := by
    refine ⟨?_, fun _ => rfl, ARM64.discv5_log_distance.equal.effects⟩
    intro i member
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

end ARM64.discv5_lookup_distances
