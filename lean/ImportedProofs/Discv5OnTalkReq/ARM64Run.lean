import ImportedProofs.Discv5OnTalkReq.ARM64Chain

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.ARM64.Access} {ys : Reply.ARM64.Trace} {v : State} {e : Trace}

theorem Interface.send (h : Interface id c initial) (call : ReqidOut.ARM64.Completed (first initial) t xs) :
    Replay initial.pc (continuation initial) t (middle initial.pc l id) (second initial.pc t) ∧
    Parameters l id (childPC initial.pc .reply) (sitePC initial.pc 15) (second initial.pc t) ∧
    Reply.ARM64.Entry (response id) c (second initial.pc t) ∧
    fixedRegs (second initial.pc t) = fixedRegs initial := by
  have o := h.origin
  have e := o.enter h.finish
  obtain ⟨back,fixed⟩ := o.after_finish e call
  have out := (finish_bytes o.args e call).1
  have u := parameters back out
  have kept := o.retains e call
  have host := establish o.space o.arch u kept.input kept.fields (h.host _ _ call)
  refine ⟨?_,u,host,(second_fixed initial.pc t).trans fixed⟩

  have frame := finish_effect o.args o.space e call
  have first := (Start.called_frame (code := code) (l := l) (initial := initial))
  have same (q) (text : code q) : t.mem.read8 q = initial.mem.read8 q := by
    obtain ⟨f,a,z⟩ := o.space.text (.inl text)
    exact (frame q f a z).trans ((first q f a).trans (o.save q f (o.space.separate q text)))
  have after (q) (text : code q) : (appended initial.pc t).mem.read8 q = initial.mem.read8 q := by
    obtain ⟨f,_,z⟩ := o.space.text (.inl text)
    have ne : q ≠ OnTalkReq.destination l id := fun eq => z (eq.symm ▸ o.space.last)
    exact ((stored initial.pc out).outside q f ne).trans (same q text)
  obtain ⟨exec,write⟩ := h.exec _ _ call
  have start := append_empty o.entry ⟨back.pc,back.live,o.loaded same exec⟩ (by rw [out]; exact write)
  have next : Cursor initial 11 (appended initial.pc t) := ⟨rfl,back.live,o.loaded after (by
    intro j
    change (t.mem.writeBytes (t.readReg64 .x0) [128]).canExec _ _ = true
    unfold Memory.canExec
    rw [Copy.ARM64.writeBytes_allPerm]
    exact exec j)⟩
  rw [out] at start
  exact start.append (reply_call o.entry next)

theorem Interface.restore (h : Interface id c initial) (call : ReqidOut.ARM64.Completed (first initial) t xs)
    (body : Reply.ARM64.Execution c (second initial.pc t) ys v) :
    ∃ u, Replay initial.pc (continuation initial) v (finishTrace initial) u ∧ u.mem = v.mem ∧
      SendMessage.ARM64.Returned l initial u ∧ SendMessage.Functional l i initial.mem u.mem ∧
      (∀ q, code q → u.mem.read8 q = initial.mem.read8 q) := by
  have o := h.origin
  have kept := o.retains (o.enter h.finish) call
  obtain ⟨_,params,host,fixed⟩ := h.send call
  have ret := links.send.abi l i (response id) (loan l code) c (second initial.pc t) host ys v body
  have out := links.send.reference l i (response id) (loan l code) c (second initial.pc t) host ys v body
  have race := links.send.concurrency l i (response id) (loan l code) c (second initial.pc t) host ys v body
  have preserved : ∀ q, loan l code q → v.mem.read8 q = (second initial.pc t).mem.read8 q :=
    race.text
  have save : SameBytes (pushed initial 6).mem v.mem (outer l) :=
    kept.saved.trans ⟨o.space.outer_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨exec,read⟩ := h.exit _ _ call _ _ body
  obtain ⟨u,path,eq,abi⟩ := leave o params ret fixed save
    (o.loaded text exec) read
  have same : u.mem = v.mem := eq
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out.1
  · rw [same]
    exact text

theorem run_whole (h : Interface id c initial) : ∃ e v, Execution c initial e v := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination (first initial) (h.origin.enter h.finish)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨ev,z,send⟩ := (links.send.termination l i (response id) (loan l code) c (second initial.pc u) host).1
  obtain ⟨w,ret,_⟩ := h.restore call send
  have len := sizes initial l id
  exact ⟨⟨_,obs,_,ev,_⟩,w,_,u,_,z,h.origin.run,len.1,call,path,len.2.1,send,ret,len.2.2⟩

end Discv5.OnTalkReq.ARM64
