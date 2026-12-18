import Requirements.Discv5TimersARM64

namespace ARM64.discv5_timers
open Discv5.Baseline Discv5.Timers Discv5.Timers.ARM64

theorem equal : Equal Discv5.Timers.ARM64.requirements where
  reference := by
    intro l i b allocated code initial c g es v run
    exact ⟨(g.env.complete.2 _ _ run).2.2,settled g run⟩
  abi := by
    intro l i b allocated code initial c g es v run
    exact (g.env.complete.2 _ _ run).2.1.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro l i b allocated code initial c g es v run
    exact protection g run
  termination := by
    intro l i b allocated code initial c g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro l i b allocated code initial c g es v run
    exact race_free g run
  publicTrace := by
    intro l i b b' allocated code initial other c c' g h same es fs v w left right
    exact (disclose g h same left right).1
  disclosure := by
    intro l i b b' allocated code initial other c c' g h same es fs v w left right
    exact (disclose g h same left right).2
  timing := by
    intro l i b b' allocated code initial other c c' g h same es fs v w left right cost
    exact congrArg cost ((disclose g h same left right).1)
  effects := by
    intro l i b allocated code initial c g es v run
    exact settled g run

end ARM64.discv5_timers
