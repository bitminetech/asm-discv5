import ImportedProofs.Discv5Reply.ARM64Chain

namespace Discv5.Reply.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)
variable {c : SendMessage.ARM64.Context l i (loan l code)} {xs : List MsgFinish.ARM64.Access} {ys : List SendMessage.ARM64.Event} {v : State}

theorem Interface.send (h : Interface r c initial) (call : MsgFinish.ARM64.Completed (first initial) t xs) :
    Replay initial.pc (continuation initial) t (sendEvents initial.pc) (sendCall initial.pc t) ∧
    Parameters l (childPC initial.pc .send) (sitePC initial.pc 13) (sendCall initial.pc t) ∧
    SendMessage.ARM64.Interface c (sendCall initial.pc t) ∧
    fixedRegs (sendCall initial.pc t) = fixedRegs initial := by
  have o := h.origin
  have e := o.enter h.finish
  obtain ⟨back,fixed⟩ := o.after_finish e call
  have u := parameters o.space.reply back
  have kept := o.retains e call
  have host := establish o.space o.arch h.target h.returnPC u o.input kept (h.host _ _ call)
  refine ⟨?_,u,host,(second_fixed initial.pc t).trans fixed⟩
  have frame := finish_effect o.args o.space e call
  have same (q) (text : code q) : t.mem.read8 q = initial.mem.read8 q := by
    obtain ⟨f,a,z⟩ := o.space.preserved (.inl text)
    have first := (Start.called_frame (code := code) (l := l) (initial := initial))
    exact (frame q f a z).trans ((first q f a).trans (o.save q f (o.space.text q text).1))
  exact second_run o back (o.loaded same (h.exec _ _ call))

theorem Interface.restore (h : Interface r c initial) (call : MsgFinish.ARM64.Completed (first initial) t xs)
    (body : SendMessage.ARM64.Execution c (sendCall initial.pc t) ys v) :
    ∃ u, Replay initial.pc (continuation initial) v (finishTrace initial) u ∧ u.mem = v.mem ∧
      SendMessage.ARM64.Returned l initial u ∧ SendMessage.Functional l i initial.mem u.mem ∧
      (∀ q, code q → u.mem.read8 q = initial.mem.read8 q) := by
  have o := h.origin
  have kept := o.retains (o.enter h.finish) call
  obtain ⟨_,params,host,fixed⟩ := h.send call
  have ret := links.send.abi l i (loan l code) c (sendCall initial.pc t) host ys v body
  have out := links.send.reference l i (loan l code) c (sendCall initial.pc t) host ys v body
  have race := links.send.concurrency l i (loan l code) c (sendCall initial.pc t) host ys v body
  have preserved : ∀ q, loan l code q → v.mem.read8 q = (sendCall initial.pc t).mem.read8 q :=
    race.text
  have save : SameBytes (pushed initial 6).mem v.mem (upper l) :=
    kept.saved.trans ⟨o.space.upper_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨exec,read⟩ := h.exit _ _ call _ _ body
  obtain ⟨u,path,eq,abi⟩ := leave o params ret fixed save
    (o.loaded text exec) read
  have same : u.mem = v.mem := eq
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out
  · rw [same]
    exact text

theorem run_whole (h : Interface r c initial) : ∃ e v, Execution c initial e v := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination (first initial) (h.origin.enter h.finish)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨ev,z,send⟩ := (links.send.termination l i (loan l code) c (sendCall initial.pc u) host).1
  obtain ⟨w,ret,_⟩ := h.restore call send
  have len := sizes initial
  exact ⟨⟨_,obs,_,ev,_⟩,w,_,u,_,z,h.origin.run,len.1,call,path,len.2.1,send,ret,len.2.2⟩

end Discv5.Reply.ARM64
