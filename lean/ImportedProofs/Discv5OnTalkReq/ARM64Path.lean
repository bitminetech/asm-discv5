import ImportedProofs.Discv5OnTalkReq.ARM64Run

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

variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.ARM64.Access} {ys : Reply.ARM64.Trace} {v : State} {e : Trace}

structure Path (id : Id) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial : State)
    (e : Trace) (t z v : State) : Prop where
  pre : e.save = (startTrace initial)
  finish : ReqidOut.ARM64.Completed (first initial) t e.finish
  setup : e.setup = (middle initial.pc l id)
  entry : Reply.ARM64.Entry (response id) c (second initial.pc t)
  send : Reply.ARM64.Execution c (second initial.pc t) e.send z
  post : e.restore = (finishTrace initial)
  memory : v.mem = z.mem

theorem decompose (h : Interface id c initial) (run : Execution c initial e v) :
    (∃ t z, Path id c initial e t z v) ∧
    SendMessage.ARM64.Returned l initial v ∧ SendMessage.Functional l i initial.mem v.mem ∧
    (∀ q, code q → v.mem.read8 q = initial.mem.read8 q) := by
  obtain ⟨u,k,w,z,a,na,call,d,nd,send,f,nf⟩ := run
  have len := sizes initial l id
  obtain ⟨rfl,pre⟩ := h.origin.run.segment_unique a (len.1.trans na.symm)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨rfl,mid⟩ := path.segment_unique d (len.2.1.trans nd.symm)
  obtain ⟨out,final,mem,abi,data,text⟩ := h.restore call send
  obtain ⟨rfl,post⟩ := f.segment_unique final (nf.trans len.2.2.symm)
  exact ⟨⟨k,z,pre.symm,call,mid.symm,host,send,post,mem⟩,abi,data,text⟩

theorem bounded (h : Interface id c initial) :
    ∃ t xs w ws, ReqidOut.ARM64.Completed (first initial) t xs ∧ MsgFinish.ARM64.Completed (Reply.ARM64.first (second initial.pc t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 111 + (20 + 6500 + SendMessage.ARM64.instructionBound c (Reply.ARM64.sendCall (second initial.pc t).pc w)) := by
  have entry := h.origin.enter h.finish
  obtain ⟨t,xs,call,small,_⟩ := links.finish.termination (first initial) entry
  have size := h.origin.args.size
  have fit := h.origin.space.idSize
  rw [size] at small
  obtain ⟨_,w,ws,inner,bound⟩ := links.send.termination l i (response id) (loan l code) c (second initial.pc t) (h.send call).2.2.1
  refine ⟨t,xs,w,ws,call,inner,?_⟩
  intro e v executed
  obtain ⟨u,z,p⟩ := (decompose h executed).1
  obtain ⟨eq,trace⟩ := ReqidOut.ARM64.Replay.first_unique p.finish.1 call.1 p.finish.2.1 call.2.1
  subst u
  have last := bound _ _ p.send
  have len := sizes initial l id
  rw [Trace.steps,p.pre,p.setup,p.post,len.1,len.2.1,len.2.2,trace]
  omega

end Discv5.OnTalkReq.ARM64
