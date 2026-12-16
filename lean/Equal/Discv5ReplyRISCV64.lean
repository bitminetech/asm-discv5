import Requirements.Discv5ReplyRISCV64

namespace RISCV64.discv5_reply
open Discv5.Baseline Discv5.Reply Discv5.Reply.RISCV64

theorem equal : Equal Discv5.Reply.RISCV64.requirements where
  reference := by
    intro p base l i r code c initial g e v run
    exact ⟨(decompose g.env run).2.2.1,g.env.origin.space.content.ethlib⟩
  abi := by
    intro p base l i r code c initial g e v run
    exact (decompose g.env run).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i r code c initial g e v run
    exact protection g run
  termination := by
    intro p base l i r code c initial g
    exact terminates g
  concurrency := by
    intro p base l i r code c initial g e v run
    exact race_free g run
  publicTrace := by
    intro p base l i k r r' code c d initial other g h same e f v w left right
    exact public_trace g.env h.env same left right
  disclosure := by
    intro p base l i k r r' code c d initial other g h same e f v w left right
    exact Discv5.SendMessage.disclose same.choices (decompose g.env left).2.2.1
      (decompose h.env right).2.2.1
  timing := by
    intro p base l i k r r' code c d initial other g h same e f v w left right cost
    exact congrArg cost (public_trace g.env h.env same left right)
  effects := by
    intro p base l i r code c initial g e v run
    obtain ⟨⟨t,z,path⟩,_,out,_⟩ := decompose g.env run
    exact ⟨Discv5.SendMessage.account g.env.origin.space.valid out,t,z,path,
      (Discv5.SendMessage.RISCV64.correct path.entry.call path.send).1⟩

end RISCV64.discv5_reply
