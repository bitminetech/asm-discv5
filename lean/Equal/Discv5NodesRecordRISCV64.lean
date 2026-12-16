import Requirements.Discv5NodesRecordRISCV64

namespace RISCV64.discv5_nodes_record
open Discv5.Baseline Discv5.NodesRecord.RISCV64

theorem equal : Equal Discv5.NodesRecord.RISCV64.requirements where
  reference := by
    intro l p base s linked e _ history t run
    exact run.correct.matchesReference
  abi := by
    intro l p base s linked e _ history t run
    exact run.returned
  memorySafety := by
    refine ⟨links, ?_⟩
    intro l p base s linked e c history t run
    exact run.protection c
  termination := by
    intro l p base s linked e _
    exact ⟨terminate e,fun _ _ run => run.correct.bounded⟩
  concurrency := by
    intro l p base s linked e _ history t run
    exact ⟨run.race_free,run.peer_frame⟩
  publicTrace := by
    intro l p base s t linked e f _ _ same
    constructor
    · intro ha hb u w left right
      have paired := pair_runs same left right
      exact ⟨paired,paired.wrapper same⟩
    · obtain ⟨h,u,w,left,right,_,_,wrapper⟩ := common_history same
      exact ⟨h,u,w,left,right,wrapper⟩
  disclosure := by
    intro l p base s t linked e f _ _ same ha hb u w left right
    exact Discv5.NodesRecord.RISCV64.disclosure same left right
  timing := by
    intro l p base s t linked e f _ _ same cost
    obtain ⟨h,u,w,left,right,_,_,wrapper⟩ := common_history same
    exact ⟨h,h,u,w,left,right,congrArg (fun trace => cost trace h) wrapper⟩
  effects := by
    refine ⟨local_only, ?_⟩
    intro l p base s linked e _ history t run
    exact ⟨run.returned.effects,run.returned.frame⟩

end RISCV64.discv5_nodes_record
