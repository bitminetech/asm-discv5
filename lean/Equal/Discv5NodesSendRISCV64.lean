import Requirements.Discv5NodesSendRISCV64

namespace RISCV64.discv5_nodes_send
open Discv5.Baseline Discv5.NodesSend Discv5.NodesSend.RISCV64

theorem equal : Equal Discv5.NodesSend.RISCV64.requirements where
  reference := by
    intro p base l i r code c initial g e v run
    have space := g.env.origin.space
    exact ⟨(decompose g.env run).result,exact_message space.valid space.inner.content⟩
  abi := by
    intro p base l i r code c initial g e v run
    exact (decompose g.env run).abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i r code c initial g e v run
    exact protection g run
  termination := by
    intro p base l i r code c initial g
    exact Discv5.NodesSend.RISCV64.termination g.env
  concurrency := by
    intro p base l i r code c initial g e v run
    exact race_free g run
  publicTrace := by
    intro p base l i k r code c c' initial other g h same e f v w left right
    exact public_trace g.env h.env same left right
  disclosure := by
    intro p base l i k r code c c' initial other g h same e f v w left right
    exact Discv5.SendMessage.disclose same.choices (decompose g.env left).result
      (decompose h.env right).result
  timing := by
    intro p base l i k r code c c' initial other g h same e f v w left right cost
    exact congrArg cost (public_trace g.env h.env same left right)
  effects := by
    intro p base l i r code c initial g e v run
    have out := decompose g.env run
    obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
    exact ⟨Discv5.SendMessage.account g.env.origin.space.inner.valid out.result,
      m,z,atReply,host,body,eq,(links.send.effects p (childPC base .reply) l i (response r) (loan l code) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) host _ _ body).2⟩

end RISCV64.discv5_nodes_send
