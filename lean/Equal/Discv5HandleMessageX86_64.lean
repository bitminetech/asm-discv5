import Requirements.Discv5HandleMessageX86_64

namespace X86_64.discv5_handle_message
open Discv5.Baseline Discv5.HandleMessage Discv5.HandleMessage.X86_64

theorem equal : Equal Discv5.HandleMessage.X86_64.requirements where
  reference := by
    intro auth l code d b initial c plaintext offset env es v path
    exact (postcondition env path).1
  abi := by
    intro auth l code d b initial c plaintext offset env es v path
    exact (postcondition env path).1.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro auth l code d b initial c plaintext offset env es v path
    exact protection env path
  termination := by
    intro auth l code d b initial c plaintext offset env
    exact ⟨terminates env,fun _ _ path => limits env path⟩
  concurrency := by
    intro auth l code d b initial c plaintext offset env es v path
    have safe := protection env path
    exact ⟨safe.children,safe.mapped.noninterference⟩
  publicTrace := by
    intro auth l code d d' b b' initial other c c' plaintext offset en en' same es fs v w left right
    have pair := disclose same en en' left right
    exact ⟨pair.sameLength,pair.wrapper,pair.children⟩
  disclosure := by
    intro auth l code d d' b b' initial other c c' plaintext offset en en' same es fs v w left right
    exact disclose same en en' left right
  timing := by
    intro auth l code d d' b b' initial other c c' plaintext offset en en' same es fs v w left right cost
    exact equal_time cost (paired same en en' left right)
  effects := by
    intro auth l code d b initial c plaintext offset env es v path
    exact settled env path

end X86_64.discv5_handle_message
