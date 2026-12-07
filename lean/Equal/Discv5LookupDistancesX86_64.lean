import Proofs.Discv5LookupDistancesX86_64Public
import Equal.Discv5LogDistanceX86_64

namespace X86_64.discv5_lookup_distances

open X86 Discv5.Baseline Discv5.LookupDistances.X86_64

theorem equal : Equal requirements where
  reference _ _ _ _ entry run := (execution_of_completed X86_64.discv5_log_distance.equal entry run).answer
  abi _ _ _ _ entry run := by
    have witness := execution_of_completed X86_64.discv5_log_distance.equal entry run
    exact ⟨witness.completed.2, witness.running, witness.rsp, witness.frame⟩
  memorySafety _ _ _ _ entry run := by
    have witness := execution_of_completed X86_64.discv5_log_distance.equal entry run
    refine ⟨execution_grants X86_64.discv5_log_distance.equal entry witness, ?_⟩
    intro addr outside
    rw [witness.memory]
    exact call_memory_outside entry outside
  termination _ _ entry := by
    obtain ⟨_, _, witness⟩ := execute X86_64.discv5_log_distance.equal entry
    refine ⟨_, _, witness.completed, witness.length, ?_, ?_⟩
    · intro _ _ run
      exact run.1.unique witness.completed.1 run.2 witness.completed.2
    · intro _ _ events
      exact events.length_le witness.completed.1 witness.completed.2
  concurrency := by
    constructor
    · intro _ _ _ _ writes entry run peer event member
      have witness := execution_of_completed X86_64.discv5_log_distance.equal entry run
      exact disjoint_access writes peer (execution_grants X86_64.discv5_log_distance.equal entry witness event member)
    · intro _ _ _ _ other entry run stable otherEntry
      have witness := execution_of_completed X86_64.discv5_log_distance.equal entry run
      obtain ⟨final, _, peer⟩ := execute X86_64.discv5_log_distance.equal otherEntry
      have shared := peer_public entry stable
      have same := public_trace X86_64.discv5_log_distance.equal entry otherEntry shared witness peer
      refine ⟨final, same.symm ▸ peer.completed, (public_result shared witness peer).symm, ?_⟩
      intro addr outside
      rw [peer.memory]
      exact call_memory_outside otherEntry outside
  publicTrace _ _ _ _ _ _ _ _ e1 e2 shared a b :=
    public_trace X86_64.discv5_log_distance.equal e1 e2 shared
      (execution_of_completed X86_64.discv5_log_distance.equal e1 a)
      (execution_of_completed X86_64.discv5_log_distance.equal e2 b)
  disclosure _ _ _ _ _ _ _ _ e1 e2 shared a b := by
    have left := execution_of_completed X86_64.discv5_log_distance.equal e1 a
    have right := execution_of_completed X86_64.discv5_log_distance.equal e2 b
    exact ⟨public_trace X86_64.discv5_log_distance.equal e1 e2 shared left right,
      a.2.trans (shared.2.2.1.trans b.2.symm), public_result shared left right⟩
  timing price _ _ _ _ _ _ _ _ e1 e2 shared a b := by
    have same := public_trace X86_64.discv5_log_distance.equal e1 e2 shared
      (execution_of_completed X86_64.discv5_log_distance.equal e1 a)
      (execution_of_completed X86_64.discv5_log_distance.equal e2 b)
    exact congrArg (traceCost price) same
  effects := by
    refine ⟨?_, X86_64.discv5_log_distance.equal.effects⟩
    intro i member
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

end X86_64.discv5_lookup_distances
