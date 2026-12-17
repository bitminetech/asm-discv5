import Requirements.Discv5LookupAdvanceRISCV64

namespace RISCV64.discv5_lookup_advance
open Discv5.Baseline Discv5.LookupAdvance Discv5.LookupAdvance.RISCV64

theorem equal : Equal Discv5.LookupAdvance.RISCV64.requirements where
  reference := by
    intro p base l i peers d code initial c g es v run
    exact ⟨(g.env.complete.2 _ _ run).2.2.1,settled g run⟩
  abi := by
    intro p base l i peers d code initial c g es v run
    exact (g.env.complete.2 _ _ run).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i peers d code initial c g es v run
    exact protection g run
  termination := by
    intro p base l i peers d code initial c g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro p base l i peers d code initial c g es v run
    exact race_free g run
  publicTrace := by
    intro p base l i peers peers' d d' code initial other c c' g h same es fs v w left right
    exact every_trace same g.env h.env left right
  disclosure := by
    intro p base l i peers peers' d d' code initial other c c' g h same es fs v w left right
    exact release_all same g.env h.env left right
  timing := by
    intro p base l i peers peers' d d' code initial other c c' g h same es fs v w left right cost
    exact congrArg cost (every_trace same g.env h.env left right)
  effects := by
    intro p base l i peers d code initial c g es v run
    exact settled g run

end RISCV64.discv5_lookup_advance
