import Requirements.Discv5NodesPackX86_64

namespace X86_64.discv5_nodes_pack
open Discv5.Baseline Discv5.NodesPack Discv5.NodesPack.X86_64

theorem equal : Equal Discv5.NodesPack.X86_64.requirements where
  reference := by
    intro auth l I R code c initial flag g es v run
    have h := g.env.origin.data.data.ready
    exact ⟨plan h,(g.env.complete.2 _ _ run).2,batch_ethlib h I,
      g.env.settled run,g.env.countOnly run⟩
  abi := by
    intro auth l I R code c initial flag g es v run
    exact (g.env.complete.2 _ _ run).2.abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro auth l I R code c initial flag g es v run
    exact protection g run
  termination := by
    intro auth l I R code c initial flag g
    exact ⟨g.env.complete.1,fun _ _ run => g.env.bounded run⟩
  concurrency := by
    intro auth l I R code c initial flag g es v run
    exact race_free g run
  publicTrace := by
    intro auth auth' l I K R code c c' initial other flag g h same es fs v w left right
    exact every_trace same g.env h.env left right
  disclosure := by
    intro auth auth' l I K R code c c' initial other flag g h same es fs v w left right
    exact release_all same g.env h.env left right
  timing := by
    intro auth auth' l I K R code c c' initial other flag g h same es fs v w left right cost
    exact congrArg cost (every_trace same g.env h.env left right)
  effects := by
    intro auth l I R code c initial flag g es v run
    exact ⟨g.env.settled run,(protection g run).calls⟩

end X86_64.discv5_nodes_pack
