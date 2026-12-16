import Requirements.Discv5OnTalkReqRISCV64

namespace RISCV64.discv5_on_talkreq
open Discv5.Baseline Discv5.OnTalkReq Discv5.OnTalkReq.RISCV64

theorem equal : Equal Discv5.OnTalkReq.RISCV64.requirements where
  reference := by
    intro p base l i id code c initial g e v run
    exact ⟨(decompose g.env run).2.2.1,exact_message g.env.origin.space.idSize g.env.origin.space.inner.content⟩
  abi := by
    intro p base l i id code c initial g e v run
    exact (decompose g.env run).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i id code c initial g e v run
    exact protection g run
  termination := by
    intro p base l i id code c initial g
    exact terminates g
  concurrency := by
    intro p base l i id code c initial g e v run
    exact race_free g run
  publicTrace := by
    intro p base l i k id code c d initial other g h same e f v w left right
    exact public_trace g.env h.env same left right
  disclosure := by
    intro p base l i k id code c d initial other g h same e f v w left right
    exact Discv5.SendMessage.disclose same.choices (decompose g.env left).2.2.1
      (decompose h.env right).2.2.1
  timing := by
    intro p base l i k id code c d initial other g h same e f v w left right cost
    exact congrArg cost (public_trace g.env h.env same left right)
  effects := by
    intro p base l i id code c initial g e v run
    obtain ⟨⟨t,z,path⟩,_,out,_⟩ := decompose g.env run
    exact ⟨Discv5.SendMessage.account g.env.origin.space.inner.valid out,t,z,path,
      (links.send.effects p (childPC base .reply) l i (response id) (loan l code) c _ path.entry _ _ path.send).2⟩

end RISCV64.discv5_on_talkreq
