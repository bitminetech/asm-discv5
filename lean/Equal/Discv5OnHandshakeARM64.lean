import Requirements.Discv5OnHandshakeARM64

namespace ARM64.discv5_on_handshake
open Discv5.Baseline Discv5.OnHandshake Discv5.OnHandshake.ARM64

theorem equal : Equal Discv5.OnHandshake.ARM64.requirements where
  reference := by
    intro l code d b initial c i env es v path
    exact ((handshake_complete env.boundary).2 es v path).2
  abi := by
    intro l code d b initial c i env es v path
    exact ((handshake_complete env.boundary).2 es v path).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro l code d b initial c i env es v path
    exact protection env path
  termination := by
    intro l code d b initial c i env
    exact ⟨(handshake_complete env.boundary).1,fun _ _ path => limits (protection env path).children⟩
  concurrency := by
    intro l code d b initial c i env es v path
    have safe := protection env path
    exact ⟨safe.children,safe.mapped.noninterference⟩
  publicTrace := by
    intro l code d d' b b' initial other c c' i j en en' same es fs v w left right
    exact paired en.boundary en'.boundary same left right
  disclosure := by
    intro l code d d' b b' initial other c c' i j en en' same es fs v w left right
    exact disclose en en' same left right
  timing := by
    intro l code d d' b b' initial other c c' i j en en' same es fs v w left right cost
    exact equal_time cost (paired en.boundary en'.boundary same left right).2.2
  effects := by
    intro l code d b initial c i env es v path
    exact settled env path

end ARM64.discv5_on_handshake
