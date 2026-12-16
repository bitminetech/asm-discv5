import ImportedProofs.Discv5OnTalkReq.X86_64Run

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

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {xs : List ReqidOut.X86_64.Access} {ys : Reply.X86_64.Trace} {v : Cpu} {e : Trace}

structure Path (auth : MsgFinish.X86_64.Authority) (id : Id) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu)
    (e : Trace) (t z v : Cpu) : Prop where
  pre : e.save = (startTrace initial)
  finish : ReqidOut.X86_64.Completed (first initial) t e.finish
  setup : e.setup = (middle initial.rip (stack initial).base l id)
  entry : Reply.X86_64.Entry auth (response id) c (second initial.rip t)
  send : Reply.X86_64.Execution c (second initial.rip t) e.send z
  post : e.restore = (finishTrace initial)
  memory : v.mem = z.mem

theorem decompose (h : Interface auth id c initial) (run : Execution c initial e v) :
    (∃ t z, Path auth id c initial e t z v) ∧
    SendMessage.X86_64.Returned l initial v ∧ SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
    (∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q) := by
  obtain ⟨u,k,w,z,a,na,call,d,nd,send,f,nf⟩ := run
  have len := sizes initial l id
  obtain ⟨rfl,pre⟩ := h.origin.run.segment_unique a (len.1.trans na.symm)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨rfl,mid⟩ := path.segment_unique d (len.2.1.trans nd.symm)
  obtain ⟨out,final,mem,abi,data,text⟩ := h.restore call send
  obtain ⟨rfl,post⟩ := f.segment_unique final (nf.trans len.2.2.symm)
  exact ⟨⟨k,z,pre.symm,call,mid.symm,host,send,post,mem⟩,abi,data,text⟩

theorem bounded (h : Interface auth id c initial) :
    ∃ t xs w ws, ReqidOut.X86_64.Completed (first initial) t xs ∧ MsgFinish.X86_64.Completed (Reply.X86_64.first (second initial.rip t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 104 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (second initial.rip t).rip w)) := by
  have entry := h.origin.enter h.finish
  obtain ⟨t,xs,call,small,unique⟩ := links.finish.termination (access auth) (first initial) entry
  have size := h.origin.args.size
  have fit := h.origin.space.idSize
  rw [size] at small
  obtain ⟨_,w,ws,inner,bound⟩ := links.send.termination auth l i (response id) (loan l code) c (second initial.rip t) (h.send call).2.2.1
  refine ⟨t,xs,w,ws,call,inner,?_⟩
  intro e v executed
  obtain ⟨u,z,p⟩ := (decompose h executed).1
  obtain ⟨eq,trace⟩ := unique _ _ p.finish
  subst u
  have last := bound _ _ p.send
  have len := sizes initial l id
  rw [Trace.steps,p.pre,p.setup,p.post,len.1,len.2.1,len.2.2,trace]
  omega

end Discv5.OnTalkReq.X86_64
