import Requirements.Discv5RequestStartRISCV64

namespace RISCV64.discv5_request_start
open Discv5.Baseline Discv5.RequestStart Discv5.RequestStart.RISCV64

theorem equal : Equal Discv5.RequestStart.RISCV64.requirements where
  reference := by
    intro p base l i a code initial c g es v run
    exact ⟨(g.env.complete.2 _ _ run).2,settled g run,returns_zero g.env.origin.space.valid⟩
  abi := by
    intro p base l i a code initial c g es v run
    exact (g.env.complete.2 _ _ run).2.abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i a code initial c g es v run
    exact protection g run
  termination := by
    intro p base l i a code initial c g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro p base l i a code initial c g es v run
    exact race_free g run
  publicTrace := by
    intro p base l i i' a code initial other c d g h same es fs v w left right
    exact every_trace same g.env h.env left right
  disclosure := by
    intro p base l i i' a code initial other c d g h same es fs v w left right
    exact release_all same g.env h.env left right
  timing := by
    intro p base l i i' a code initial other c d g h same es fs v w left right cost
    exact congrArg cost (every_trace same g.env h.env left right)
  effects := by
    intro p base l i a code initial c g es v run
    exact settled g run

end RISCV64.discv5_request_start
