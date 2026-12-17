import Requirements.Discv5NodesPackRISCV64

namespace RISCV64.discv5_nodes_pack
open Discv5.Baseline Discv5.NodesPack Discv5.NodesPack.RISCV64

theorem equal : Equal Discv5.NodesPack.RISCV64.requirements where
  reference := by
    intro p base l I R code c initial flag g es v run
    have h := g.env.origin.data.data.ready
    exact ⟨plan h,(g.env.complete.2 _ _ run).2,batch_ethlib h I,
      g.env.settled run,g.env.countOnly run⟩
  abi := by
    intro p base l I R code c initial flag g es v run
    exact (g.env.complete.2 _ _ run).2.abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l I R code c initial flag g es v run
    exact protection g run
  termination := by
    intro p base l I R code c initial flag g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro p base l I R code c initial flag g es v run
    exact race_free g run
  publicTrace := by
    intro p base l I K R code c c' initial other flag g h same es fs v w left right
    exact every_trace same g.env h.env left right
  disclosure := by
    intro p base l I K R code c c' initial other flag g h same es fs v w left right
    exact release_all same g.env h.env left right
  timing := by
    intro p base l I K R code c c' initial other flag g h same es fs v w left right cost
    exact congrArg cost (every_trace same g.env h.env left right)
  effects := by
    intro p base l I R code c initial flag g es v run
    exact ⟨g.env.settled run,(protection g run).calls⟩

end RISCV64.discv5_nodes_pack
