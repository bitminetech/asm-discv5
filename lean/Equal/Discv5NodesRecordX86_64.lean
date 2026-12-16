import Requirements.Discv5NodesRecordX86_64

namespace X86_64.discv5_nodes_record
open Discv5.Baseline Discv5.NodesRecord.X86_64

theorem equal : Equal Discv5.NodesRecord.X86_64.requirements where
  reference := by
    intro l s mode e _ history t run
    exact run.correct.matchesReference
  abi := by
    intro l s mode e _ history t run
    exact run.returned
  memorySafety := by
    refine ⟨links, ?_⟩
    intro l s mode e c history t run
    exact run.protection c
  termination := by
    intro l s mode e _
    exact ⟨terminate e,fun _ _ run => run.correct.bounded⟩
  concurrency := by
    intro l s mode e _ history t run
    exact ⟨run.race_free,run.peer_frame⟩
  publicTrace := by
    intro l s t mode e f _ _ same
    constructor
    · intro ha hb u w left right
      have paired := pair_runs same left right
      exact ⟨paired,paired.wrapper same⟩
    · obtain ⟨h,u,w,left,right,_,_,wrapper⟩ := common_history same
      exact ⟨h,u,w,left,right,wrapper⟩
  disclosure := by
    intro l s t mode e f _ _ same ha hb u w left right
    exact Discv5.NodesRecord.X86_64.disclosure same left right
  timing := by
    intro l s t mode e f _ _ same cost
    obtain ⟨h,u,w,left,right,_,_,wrapper⟩ := common_history same
    exact ⟨h,h,u,w,left,right,congrArg (fun trace => cost trace h) wrapper⟩
  effects := by
    refine ⟨local_only, ?_⟩
    intro l s mode e _ history t run
    exact ⟨run.returned.effects,run.returned.frame⟩

end X86_64.discv5_nodes_record
