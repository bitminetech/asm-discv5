import Requirements.Discv5OnPingX86_64

namespace X86_64.discv5_on_ping
open Discv5.Baseline Discv5.OnPing Discv5.OnPing.X86_64

theorem equal : Equal Discv5.OnPing.X86_64.requirements where
  reference := by
    intro auth l i r d code c initial g e v run
    have out := (decompose g.env run).result
    cases h : e.answer <;> rw [h] at out
    · exact out
    have space := g.env.front.origin.space
    exact ⟨out.1,out.2.1,exact_message space.idSize space.inner.content⟩
  abi := by
    intro auth l i r d code c initial g e v run
    exact (decompose g.env run).abi
  memorySafety := by
    refine ⟨links,?_⟩
    intro auth l i r d code c initial g e v run
    exact protection g run
  termination := by
    intro auth l i r d code c initial g
    exact ⟨run_whole g.env,bounded g.env⟩
  concurrency := by
    intro auth l i r d code c initial g e v run
    exact race_free g run
  publicTrace := by
    intro auth auth' l i k r d code c c' initial other g h same e f v w left right
    exact public_trace g.env h.env same left right
  disclosure := by
    intro auth auth' l i k r d code c c' initial other g h same e f v w left right
    have eq := public_trace g.env h.env same left right
    have lout := (decompose g.env left).result
    have rout := (decompose h.env right).result
    subst f
    cases hit : e.answer <;> rw [hit] at lout rout
    · exact ⟨lout.2,rout.2⟩
    exact Discv5.SendMessage.disclose same.choices lout.2.1 rout.2.1
  timing := by
    intro auth auth' l i k r d code c c' initial other g h same e f v w left right cost
    exact congrArg cost (public_trace g.env h.env same left right)
  effects := by
    intro auth l i r d code c initial g e v run
    have out := (decompose g.env run).result
    cases hit : e.answer <;> rw [hit] at out
    · exact out.2
    obtain ⟨_,_,_,_,_,_,path,_⟩ := out.2.2
    exact ⟨Discv5.SendMessage.account g.env.front.origin.space.inner.valid out.2.1,
      _,_,_,_,_,_,path,(links.send.effects auth l i (response r) (loan l code) c _ path.replyEntry _ _ path.replyCall).2⟩

end X86_64.discv5_on_ping
