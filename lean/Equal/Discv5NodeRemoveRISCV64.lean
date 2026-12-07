import Proofs.Discv5NodeRemoveRISCV64Public

namespace RISCV64.discv5_node_remove

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeRemove.RISCV64
open Discv5.Requirements.NodeRemove.RISCV64

theorem equal : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ _ entry replay => (post entry replay).2.1
  abi := by
    intro _ _ _ _ entry replay
    exact ⟨replay.2, (post entry replay).2.2.1⟩
  memorySafety := by
    intro _ s entry
    constructor
    · intro reached trace execution
      exact (prefix_info entry execution).2
    · intro final trace completed
      have traceEq := (post entry completed).1
      exact ⟨fun access found => allowed_access entry access (traceEq ▸ found),
        permitted_fetch entry completed⟩
  termination := by
    intro place s entry
    constructor
    · obtain ⟨final, replay, returned, _, _⟩ := run_call entry.call
      exact ⟨final, _, ⟨replay.raw, returned⟩, trace_bound place s⟩
    · intro reached trace prefixRun
      exact Nat.le_trans (prefix_info entry prefixRun).1 (trace_bound place s)
  concurrency := by
    intro p q a b af bf x y left right same first second
    exact ⟨writes_agree left same, traces_agree left right same.1 first second,
      (post left first).2.1, (post right second).2.1⟩
  publicTrace := fun _ _ _ _ _ _ _ _ left right same first second =>
    traces_agree left right same first second
  disclosure := by
    intro p q a b af bf x y left right same first second
    exact ⟨traces_agree left right same.1 first second, (post left first).2.1, (post right second).2.1⟩
  timing := by
    constructor
    · decide +kernel
    · intro model p q a b af bf x y left right same first second
      rw [traces_agree left right same first second]
  effects := by
    intro place s reached trace entry execution
    have state := (prefix_info entry execution).2
    exact ⟨state.2, state.1.tags, state.1.output⟩

end RISCV64.discv5_node_remove
