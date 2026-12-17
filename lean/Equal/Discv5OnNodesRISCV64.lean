import Requirements.Discv5OnNodesRISCV64

namespace RISCV64.discv5_on_nodes
open Discv5.Baseline Discv5.OnNodes Discv5.OnNodes.RISCV64

theorem equal : Equal Discv5.OnNodes.RISCV64.requirements where
  reference := by
    intro p base l i d code initial c g es v run
    exact ⟨(g.env.complete.2 _ _ run).2.2,settled g run⟩
  abi := by
    intro p base l i d code initial c g es v run
    exact (g.env.complete.2 _ _ run).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i d code initial c g es v run
    exact protection g run
  termination := by
    intro p base l i d code initial c g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro p base l i d code initial c g es v run
    exact race_free g run
  publicTrace := by
    intro p base l i d d' code initial other c c' g h same calls es fs v w left right
    exact (trace same calls g.env h.env left right).1
  disclosure := by
    intro p base l i d d' code initial other c c' g h same calls es fs v w left right
    exact (trace same calls g.env h.env left right).2
  timing := by
    intro p base l i d d' code initial other c c' g h same calls es fs v w left right cost
    exact charge_trace (trace same calls g.env h.env left right).1 cost
  effects := by
    intro p base l i d code initial c g es v run
    exact settled g run

end RISCV64.discv5_on_nodes
