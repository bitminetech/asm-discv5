import Requirements.Discv5OnPingRISCV64

namespace RISCV64.discv5_on_ping
open Discv5.Baseline Discv5.OnPing Discv5.OnPing.RISCV64

theorem equal : Equal Discv5.OnPing.RISCV64.requirements where
  reference := by
    intro p base l i r d code c initial g e v run
    have out := (decompose g.env run).result
    cases h : e.answer <;> rw [h] at out
    · exact out
    have space := g.env.front.origin.space
    exact ⟨out.1,out.2.1,exact_message space.idSize space.inner.content⟩
  abi := by
    intro p base l i r d code c initial g e v run
    exact (decompose g.env run).abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro p base l i r d code c initial g e v run
    exact protection g run
  termination := by
    intro p base l i r d code c initial g
    exact ⟨run_whole g.env,bounded g.env⟩
  concurrency := by
    intro p base l i r d code c initial g e v run
    exact race_free g run
  publicTrace := by
    intro p base l i k r d code c c' initial other g h same e f v w left right
    exact public_trace g.env h.env same left right
  disclosure := by
    intro p base l i k r d code c c' initial other g h same e f v w left right
    have eq := public_trace g.env h.env same left right
    have lout := (decompose g.env left).result
    have rout := (decompose h.env right).result
    subst f
    cases hit : e.answer <;> rw [hit] at lout rout
    · exact ⟨lout.2,rout.2⟩
    exact Discv5.SendMessage.disclose same.choices lout.2.1 rout.2.1
  timing := by
    intro p base l i k r d code c c' initial other g h same e f v w left right cost
    exact congrArg cost (public_trace g.env h.env same left right)
  effects := by
    intro p base l i r d code c initial g e v run
    have out := (decompose g.env run).result
    cases hit : e.answer <;> rw [hit] at out
    · exact out.2
    obtain ⟨_,_,_,_,_,_,path,_⟩ := out.2.2
    exact ⟨Discv5.SendMessage.account g.env.front.origin.space.inner.valid out.2.1,
      _,_,_,_,_,_,path,(links.send.effects p (childPC base .reply) l i (response r) (loan l code) c _ path.replyEntry _ _ path.replyCall).2⟩

end RISCV64.discv5_on_ping
