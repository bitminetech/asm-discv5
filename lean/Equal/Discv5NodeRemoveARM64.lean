import Proofs.Discv5NodeRemoveARM64Public

namespace ARM64.discv5_node_remove

open Arm64 Discv5.Baseline Discv5.Model.NodeRemove.ARM64
open Discv5.Requirements.NodeRemove.ARM64

private theorem prefixInfo {s reached : State} {n : Nat}
    (entry : Entry s) (prefixRun : NativePrefix s n s reached) :
    n ≤ bound ∧ Preserves s reached ∧ reached.status = .Running ∧ OutsideUnchanged s reached := by
  obtain ⟨_, run, returned, _⟩ := run_call entry.call
  have live := run.kept.live.trans entry.call.start.live
  obtain ⟨num, kept, running, cells⟩ := prefix_matches run returned live prefixRun (outside_event entry)
  exact ⟨Nat.le_trans num (trace_bound s), kept, running, cells⟩

theorem equal : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ entry replay => (post entry replay).2.1
  abi := by
    intro s final trace entry replay
    have preserve := (post entry replay).2.2
    have same := congrArg State.sp preserve.ambientEq
    exact ⟨replay.2, preserve, same⟩
  memorySafety := by
    intro s entry
    constructor
    · intro n reached execution
      exact (prefixInfo entry execution).2
    · intro final trace completed
      have traceEq := (post entry completed).1
      exact ⟨fun access found => allowed_access entry access (traceEq ▸ found),
        allowed_fetch entry completed⟩
  termination := by
    intro s entry
    constructor
    · obtain ⟨final, replay, returned, _⟩ := run_call entry.call
      exact ⟨final, _, ⟨replay.raw, returned⟩, replay_native entry replay.raw, trace_bound s⟩
    · intro n reached prefixRun
      exact (prefixInfo entry prefixRun).1
  concurrency := by
    intro a b af bf x y left right same first second
    exact ⟨traces_agree left right same.1 first second, writes_agree left same,
      (post left first).2.1, (post right second).2.1⟩
  publicTrace := fun _ _ _ _ _ _ left right same first second =>
    traces_agree left right same first second
  disclosure := by
    intro a b af bf x y left right same first second
    exact ⟨traces_agree left right same.1 first second, (post left first).2.1, (post right second).2.1⟩
  timing := by
    constructor
    · decide +kernel
    · intro model a b af bf x y left right same first second
      rw [traces_agree left right same first second]
  effects := by
    intro s n reached entry replay
    have state := prefixInfo entry replay
    have oracle := congrArg State.oracleIdx state.2.1.ambientEq
    have trace := congrArg State.trace state.2.1.ambientEq
    exact ⟨state.2.2.2, oracle, trace⟩

end ARM64.discv5_node_remove
