import Requirements.Discv5LookupAdvanceX86_64

namespace X86_64.discv5_lookup_advance
open Discv5.Baseline Discv5.LookupAdvance Discv5.LookupAdvance.X86_64

theorem equal : Equal Discv5.LookupAdvance.X86_64.requirements where
  reference := by
    intro l i peers d code initial auth c g es v run
    exact ⟨(g.env.complete.2 _ _ run).2.2.1,settled g run⟩
  abi := by
    intro l i peers d code initial auth c g es v run
    exact (g.env.complete.2 _ _ run).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro l i peers d code initial auth c g es v run
    exact protection g run
  termination := by
    intro l i peers d code initial auth c g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro l i peers d code initial auth c g es v run
    exact race_free g run
  publicTrace := by
    intro l i peers peers' d d' code initial other auth c c' g h same es fs v w left right
    exact every_trace same g.env h.env left right
  disclosure := by
    intro l i peers peers' d d' code initial other auth c c' g h same es fs v w left right
    exact release_all same g.env h.env left right
  timing := by
    intro l i peers peers' d d' code initial other auth c c' g h same es fs v w left right cost
    exact congrArg cost (every_trace same g.env h.env left right)
  effects := by
    intro l i peers d code initial auth c g es v run
    exact settled g run

end X86_64.discv5_lookup_advance
