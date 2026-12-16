import ImportedProofs.Discv5OnTalkReq.X86_64Chain

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.X86_64.Access} {ys : Reply.X86_64.Trace} {v : Cpu} {e : Trace}

theorem Interface.send (h : Interface auth id c initial) (call : ReqidOut.X86_64.Completed (first initial) t xs) :
    Replay initial.rip (continuation initial) t (middle initial.rip (OnTalkReq.X86_64.stack initial).base l id) (second initial.rip t) ∧
    Parameters l id (childPC initial.rip .reply) (sitePC initial.rip 14) (second initial.rip t) ∧
    Reply.X86_64.Entry auth (response id) c (second initial.rip t) ∧
    fixedRegs (second initial.rip t) = fixedRegs initial := by
  have o := h.origin
  have e := o.enter h.finish
  obtain ⟨back,fixed⟩ := o.after_finish e call
  have out := (finish_bytes o.args e call).1
  have u := parameters o back out
  have kept := o.retains e call
  have host := establish o.space o.arch u kept.input kept.fields (h.host _ _ call)
  refine ⟨?_,u,host,(second_fixed initial.rip t).trans fixed⟩

  have frame := finish_effect o.args o.space e call
  have first := o.called_frame
  have same (q) (text : code q) : (byteView t.mem).read8 q = (byteView initial.mem).read8 q := by
    obtain ⟨f,a,z⟩ := o.space.text (.inl text)
    exact (frame q f a z).trans ((first q f a).trans (o.save q f (o.space.separate q text)))
  have after (q) (text : code q) : (byteView (appended initial.rip t).mem).read8 q = (byteView initial.mem).read8 q := by
    obtain ⟨f,_,z⟩ := o.space.text (.inl text)
    have ne : q ≠ OnTalkReq.destination l id := fun eq => z (eq.symm ▸ o.space.last)
    exact ((stored initial.rip out).outside q f ne).trans (same q text)
  have start := append_empty o.entry ⟨back.pc,back.live,o.loaded same⟩
  have next : Cursor initial 10 (appended initial.rip t) := ⟨rfl,back.live,o.loaded after⟩
  have rest := reply_call o.entry next (o.child .reply)
  rw [out] at start
  change Replay _ _ _ (replyEvents initial.rip t.regs.rsp) _ at rest
  rw [back.sp] at rest
  exact start.append rest

theorem Interface.restore (h : Interface auth id c initial) (call : ReqidOut.X86_64.Completed (first initial) t xs)
    (body : Reply.X86_64.Execution c (second initial.rip t) ys v) :
    ∃ u, Replay initial.rip (continuation initial) v (finishTrace initial) u ∧ u.mem = v.mem ∧
      SendMessage.X86_64.Returned l initial u ∧ SendMessage.Functional l i (byteView initial.mem) (byteView u.mem) ∧
      (∀ q, code q → (byteView u.mem).read8 q = (byteView initial.mem).read8 q) := by
  have o := h.origin
  have kept := o.retains (o.enter h.finish) call
  obtain ⟨_,params,host,fixed⟩ := h.send call
  have ret := links.send.abi auth l i (response id) (loan l code) c (second initial.rip t) host ys v body
  have out := links.send.reference auth l i (response id) (loan l code) c (second initial.rip t) host ys v body
  have race := links.send.concurrency auth l i (response id) (loan l code) c (second initial.rip t) host ys v body
  have preserved : ∀ q, loan l code q → (byteView v.mem).read8 q = (byteView (second initial.rip t).mem).read8 q :=
    race.text
  have save : SameBytes (byteView (frameState initial).mem) (byteView v.mem) (outer l) :=
    kept.saved.trans ⟨o.space.outer_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨u,path,eq,abi⟩ := leave o params ret fixed save
    (o.loaded text)
  have same : (byteView u.mem) = (byteView v.mem) := congrArg byteView eq
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out.1
  · rw [same]
    exact text

theorem run_whole (h : Interface auth id c initial) : ∃ e v, Execution c initial e v := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination (access auth) (first initial) (h.origin.enter h.finish)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨ev,z,send⟩ := (links.send.termination auth l i (response id) (loan l code) c (second initial.rip u) host).1
  obtain ⟨w,ret,_⟩ := h.restore call send
  have len := sizes initial l id
  exact ⟨⟨_,obs,_,ev,_⟩,w,_,u,_,z,h.origin.run,len.1,call,path,len.2.1,send,ret,len.2.2⟩

end Discv5.OnTalkReq.X86_64
