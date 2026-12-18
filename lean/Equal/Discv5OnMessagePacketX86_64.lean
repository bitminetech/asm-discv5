import Requirements.Discv5OnMessagePacketX86_64

namespace X86_64.discv5_on_message_packet
open Discv5.Baseline Discv5.OnMessagePacket Discv5.OnMessagePacket.X86_64

theorem equal : Equal Discv5.OnMessagePacket.X86_64.requirements where
  reference := by
    intro auth l code d b initial c i env es v path
    exact ((packet_complete env.boundary).2 es v path).2
  abi := by
    intro auth l code d b initial c i env es v path
    exact ((packet_complete env.boundary).2 es v path).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro auth l code d b initial c i env es v path
    exact protection env path
  termination := by
    intro auth l code d b initial c i env
    exact ⟨(packet_complete env.boundary).1,fun _ _ path => limits env.boundary path⟩
  concurrency := by
    intro auth l code d b initial c i env es v path
    have safe := protection env path
    exact ⟨safe.children,safe.mapped.noninterference⟩
  publicTrace := by
    intro auth l code d d' b b' initial other c c' i j en en' same es fs v w left right
    exact paired en.boundary en'.boundary same left right
  disclosure := by
    intro auth l code d d' b b' initial other c c' i j en en' same es fs v w left right
    exact disclose en en' same left right
  timing := by
    intro auth l code d d' b b' initial other c c' i j en en' same es fs v w left right cost
    exact equal_time cost (paired en.boundary en'.boundary same left right).2.2
  effects := by
    intro auth l code d b initial c i env es v path
    exact settled env path

end X86_64.discv5_on_message_packet
