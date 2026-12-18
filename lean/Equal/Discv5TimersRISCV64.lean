import Requirements.Discv5TimersRISCV64

namespace RISCV64.discv5_timers
open Discv5.Baseline Discv5.Timers Discv5.Timers.RISCV64

theorem equal : Equal Discv5.Timers.RISCV64.requirements where
  reference := by
    intro p base l i b allocated code initial c g es v run
    exact ⟨(g.env.complete.2 _ _ run).2.2,settled g run⟩
  abi := by
    intro p base l i b allocated code initial c g es v run
    exact (g.env.complete.2 _ _ run).2.1.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i b allocated code initial c g es v run
    exact protection g run
  termination := by
    intro p base l i b allocated code initial c g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro p base l i b allocated code initial c g es v run
    exact race_free g run
  publicTrace := by
    intro p base l i b b' allocated code initial other c c' g h same es fs v w left right
    exact (disclose g h same left right).1
  disclosure := by
    intro p base l i b b' allocated code initial other c c' g h same es fs v w left right
    exact (disclose g h same left right).2
  timing := by
    intro p base l i b b' allocated code initial other c c' g h same es fs v w left right cost
    exact congrArg cost ((disclose g h same left right).1)
  effects := by
    intro p base l i b allocated code initial c g es v run
    exact settled g run

end RISCV64.discv5_timers
