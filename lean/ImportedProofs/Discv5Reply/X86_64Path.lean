import ImportedProofs.Discv5Reply.X86_64Run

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

variable {c : SendMessage.X86_64.Context l i (loan l code)} {xs : List MsgFinish.X86_64.Access} {ys : List SendMessage.X86_64.Event} {v : Cpu} {e : Trace}

structure Path (c : SendMessage.X86_64.Context l i (loan l code)) (initial : Cpu)
    (e : Trace) (t z v : Cpu) : Prop where
  pre : e.save = (startTrace initial)
  finish : MsgFinish.X86_64.Completed (first initial) t e.finish
  setup : e.setup = (sendEvents initial.rip (stack initial).base)
  entry : SendMessage.X86_64.Interface c (sendCall initial.rip t)
  send : SendMessage.X86_64.Execution c (sendCall initial.rip t) e.send z
  post : e.restore = (finishTrace initial)
  memory : v.mem = z.mem

theorem decompose (h : Interface auth r c initial) (run : Execution c initial e v) :
    (∃ t z, Path c initial e t z v) ∧
    SendMessage.X86_64.Returned l initial v ∧ SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
    (∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q) := by
  obtain ⟨u,k,w,z,a,na,call,d,nd,send,f,nf⟩ := run
  have len := sizes initial
  obtain ⟨rfl,pre⟩ := h.origin.run.segment_unique a (len.1.trans na.symm)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨rfl,mid⟩ := path.segment_unique d (len.2.1.trans nd.symm)
  obtain ⟨out,final,mem,abi,data,text⟩ := h.restore call send
  obtain ⟨rfl,post⟩ := f.segment_unique final (nf.trans len.2.2.symm)
  exact ⟨⟨k,z,pre.symm,call,mid.symm,host,send,post,mem⟩,abi,data,text⟩

theorem finish_limit (h : Interface auth r c initial) (run : MsgFinish.X86_64.Completed (first initial) t xs) :
    xs.length ≤ 1400 := by
  obtain ⟨_,_,_,limit,unique,_⟩ := links.finish.termination auth (first initial) (h.origin.enter h.finish)
  rw [(unique _ _ run).2]
  exact limit

/-- The size of the SendMessage budget is determined before SendMessage
    starts. The first call and all local instructions have fixed ceilings. -/
theorem bounded (h : Interface auth r c initial) (run : Execution c initial e v)
    (previous : MsgFinish.X86_64.Completed (first initial) t xs) :
    e.steps ≤ 21 + 1400 + SendMessage.X86_64.instructionBound c (sendCall initial.rip t) := by
  obtain ⟨u,z,path⟩ := (decompose h run).1
  obtain ⟨_,_,_,_,unique,_⟩ := links.finish.termination auth (first initial) (h.origin.enter h.finish)
  have eq := (unique _ _ previous).1.trans (unique _ _ path.finish).1.symm
  subst t
  have small := finish_limit h path.finish
  have bound := (links.send.termination l i (loan l code) c (sendCall initial.rip u) path.entry).2 _ _ path.send
  have len := sizes initial
  rw [Trace.steps,path.pre,path.setup,path.post,len.1,len.2.1,len.2.2]
  omega

end Discv5.Reply.X86_64
