import Requirements.Discv5NodesSendX86_64

namespace X86_64.discv5_nodes_send
open Discv5.Baseline Discv5.NodesSend Discv5.NodesSend.X86_64

theorem equal : Equal Discv5.NodesSend.X86_64.requirements where
  reference := by
    intro auth l i r code c initial g e v run
    have space := g.env.origin.space
    exact ⟨(decompose g.env run).result,exact_message space.valid space.inner.content⟩
  abi := by
    intro auth l i r code c initial g e v run
    exact (decompose g.env run).abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro auth l i r code c initial g e v run
    exact protection g run
  termination := by
    intro auth l i r code c initial g
    exact Discv5.NodesSend.X86_64.termination g.env
  concurrency := by
    intro auth l i r code c initial g e v run
    exact race_free g run
  publicTrace := by
    intro auth auth' l i k r code c c' initial other g h same e f v w left right
    exact public_trace g.env h.env same left right
  disclosure := by
    intro auth auth' l i k r code c c' initial other g h same e f v w left right
    exact Discv5.SendMessage.disclose same.choices (decompose g.env left).result
      (decompose h.env right).result
  timing := by
    intro auth auth' l i k r code c c' initial other g h same e f v w left right cost
    exact congrArg cost (public_trace g.env h.env same left right)
  effects := by
    intro auth l i r code c initial g e v run
    have out := decompose g.env run
    obtain ⟨m,z,atReply,host,body,eq⟩ := out.reply
    exact ⟨Discv5.SendMessage.account g.env.origin.space.inner.valid out.result,
      m,z,atReply,host,body,eq,(links.send.effects auth l i (response r) (loan l code) c (replyCall initial.rip m) host _ _ body).2⟩

end X86_64.discv5_nodes_send
