import ImportedProofs.Discv5Reply.ARM64Run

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

variable {c : SendMessage.ARM64.Context l i (loan l code)} {xs : List MsgFinish.ARM64.Access} {ys : List SendMessage.ARM64.Event} {v : State} {e : Trace}

structure Path (c : SendMessage.ARM64.Context l i (loan l code)) (initial : State)
    (e : Trace) (t z v : State) : Prop where
  pre : e.save = (startTrace initial)
  finish : MsgFinish.ARM64.Completed (first initial) t e.finish
  setup : e.setup = (sendEvents initial.pc)
  entry : SendMessage.ARM64.Interface c (sendCall initial.pc t)
  send : SendMessage.ARM64.Execution c (sendCall initial.pc t) e.send z
  post : e.restore = (finishTrace initial)
  memory : v.mem = z.mem

theorem decompose (h : Interface r c initial) (run : Execution c initial e v) :
    (∃ t z, Path c initial e t z v) ∧
    SendMessage.ARM64.Returned l initial v ∧ SendMessage.Functional l i initial.mem v.mem ∧
    (∀ q, code q → v.mem.read8 q = initial.mem.read8 q) := by
  obtain ⟨u,k,w,z,a,na,call,d,nd,send,f,nf⟩ := run
  have len := sizes initial
  obtain ⟨rfl,pre⟩ := h.origin.run.segment_unique a (len.1.trans na.symm)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨rfl,mid⟩ := path.segment_unique d (len.2.1.trans nd.symm)
  obtain ⟨out,final,mem,abi,data,text⟩ := h.restore call send
  obtain ⟨rfl,post⟩ := f.segment_unique final (nf.trans len.2.2.symm)
  exact ⟨⟨k,z,pre.symm,call,mid.symm,host,send,post,mem⟩,abi,data,text⟩

theorem finish_limit (h : Interface r c initial) (run : MsgFinish.ARM64.Completed (first initial) t xs) :
    xs.length ≤ 6500 := by
  obtain ⟨_,_,_,limit,_,unique,_⟩ := links.finish.termination (first initial) (h.origin.enter h.finish)
  rw [(unique _ _ run).2]
  exact limit

/-- The size of the SendMessage budget is determined before SendMessage
    starts. The first call and all local instructions have fixed ceilings. -/
theorem bounded (h : Interface r c initial) (run : Execution c initial e v)
    (previous : MsgFinish.ARM64.Completed (first initial) t xs) :
    e.steps ≤ 20 + 6500 + SendMessage.ARM64.instructionBound c (sendCall initial.pc t) := by
  obtain ⟨u,z,path⟩ := (decompose h run).1
  obtain ⟨_,_,_,_,_,unique,_⟩ := links.finish.termination (first initial) (h.origin.enter h.finish)
  have eq := (unique _ _ previous).1.trans (unique _ _ path.finish).1.symm
  subst t
  have small := finish_limit h path.finish
  have bound := (links.send.termination l i (loan l code) c (sendCall initial.pc u) path.entry).2 _ _ path.send
  have len := sizes initial
  rw [Trace.steps,path.pre,path.setup,path.post,len.1,len.2.1,len.2.2]
  omega

end Discv5.Reply.ARM64
