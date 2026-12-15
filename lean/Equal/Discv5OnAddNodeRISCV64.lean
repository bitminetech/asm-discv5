import Requirements.Discv5OnAddNodeRISCV64

namespace RISCV64.discv5_on_add_node
open Discv5.Baseline Discv5.OnAddNode.RISCV64

theorem equal : Equal Discv5.OnAddNode.RISCV64.requirements where
  reference := by
    intro l p base s linked e _ history t run
    exact run.correct.result
  abi := by
    intro l p base s linked e _ history t run
    exact run.correct.abi
  memorySafety := by
    refine ⟨links, ?_⟩
    intro l p base s linked e h history
    exact protected_access h history
  termination := by
    intro l p base s linked e _
    obtain ⟨history,t,done⟩ := complete e
    exact ⟨⟨history,t,done.run⟩,fun _ _ run => run.correct.bounded⟩
  concurrency := by
    intro l p base s linked e _ history t run
    exact ⟨race_free e history,peer_frame e run.correct.frame⟩
  publicTrace := by
    intro l p base s t linked e f _ _ same
    constructor
    · intro ha hb u w left right
      have paired := pair_runs same left right
      exact ⟨paired,pair_wrapper same paired⟩
    · obtain ⟨h,u,w,left,right,wrapper⟩ := common_history same
      exact ⟨h,u,w,left.run,right.run,wrapper⟩
  disclosure := by
    intro l p base s t linked e f _ _ same ha hb u w left right
    exact decision_public same left right
  timing := by
    intro l p base s t linked e f _ _ same cost
    obtain ⟨h,u,w,left,right,wrapper⟩ := common_history same
    exact ⟨h,h,u,w,left.run,right.run,congrArg (fun trace => cost trace h) wrapper⟩
  effects := by
    refine ⟨local_only, ?_⟩
    intro l p base s linked e _ history t run
    exact run.correct.frame

end RISCV64.discv5_on_add_node
