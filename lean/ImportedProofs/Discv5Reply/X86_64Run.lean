import ImportedProofs.Discv5Reply.X86_64Chain

namespace Discv5.Reply.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)
variable {c : SendMessage.X86_64.Context l i (loan l code)} {xs : List MsgFinish.X86_64.Access} {ys : List SendMessage.X86_64.Event} {v : Cpu}

theorem Interface.send (h : Interface auth r c initial) (call : MsgFinish.X86_64.Completed (first initial) t xs) :
    Replay initial.rip (continuation initial) t (sendEvents initial.rip (Discv5.Reply.X86_64.stack initial).base) (sendCall initial.rip t) ∧
    Parameters l (childPC initial.rip .send) (sitePC initial.rip 13) (sendCall initial.rip t) ∧
    SendMessage.X86_64.Interface c (sendCall initial.rip t) ∧
    fixedRegs (sendCall initial.rip t) = fixedRegs initial := by
  have o := h.origin
  have e := o.enter h.finish
  obtain ⟨back,fixed⟩ := o.after_finish e call
  have u := parameters o back
  have kept := o.retains e call
  have host := establish o.space o.arch h.target h.returnPC u o.input kept (h.host _ _ call)
  refine ⟨?_,u,host,(second_fixed initial.rip t).trans fixed⟩
  have frame := finish_effect o.args o.space e call
  have same (q) (text : code q) : (byteView t.mem).read8 q = (byteView initial.mem).read8 q := by
    obtain ⟨f,a,z⟩ := o.space.preserved (.inl text)
    have first := o.called_frame
    exact (frame q f a z).trans ((first q f a).trans (o.save q f (o.space.text q text).1))
  exact second_run o back (o.loaded same)

theorem Interface.restore (h : Interface auth r c initial) (call : MsgFinish.X86_64.Completed (first initial) t xs)
    (body : SendMessage.X86_64.Execution c (sendCall initial.rip t) ys v) :
    ∃ u, Replay initial.rip (continuation initial) v (finishTrace initial) u ∧ u.mem = v.mem ∧
      SendMessage.X86_64.Returned l initial u ∧ SendMessage.Functional l i (byteView initial.mem) (byteView u.mem) ∧
      (∀ q, code q → (byteView u.mem).read8 q = (byteView initial.mem).read8 q) := by
  have o := h.origin
  have kept := o.retains (o.enter h.finish) call
  obtain ⟨_,params,host,fixed⟩ := h.send call
  have ret := links.send.abi l i (loan l code) c (sendCall initial.rip t) host ys v body
  have out := links.send.reference l i (loan l code) c (sendCall initial.rip t) host ys v body
  have race := links.send.concurrency l i (loan l code) c (sendCall initial.rip t) host ys v body
  have preserved : ∀ q, loan l code q → (byteView v.mem).read8 q = (byteView (sendCall initial.rip t).mem).read8 q :=
    race.text
  have save : SameBytes (byteView (frameState initial).mem) (byteView v.mem) (upper l) :=
    kept.saved.trans ⟨o.space.upper_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨u,path,eq,abi⟩ := leave o params ret fixed save
    (o.loaded text)
  have same : (byteView u.mem) = (byteView v.mem) := congrArg byteView eq
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out
  · rw [same]
    exact text

theorem run_whole (h : Interface auth r c initial) : ∃ e v, Execution c initial e v := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination auth (first initial) (h.origin.enter h.finish)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨ev,z,send⟩ := (links.send.termination l i (loan l code) c (sendCall initial.rip u) host).1
  obtain ⟨w,ret,_⟩ := h.restore call send
  have len := sizes initial
  exact ⟨⟨_,obs,_,ev,_⟩,w,_,u,_,z,h.origin.run,len.1,call,path,len.2.1,send,ret,len.2.2⟩

end Discv5.Reply.X86_64
