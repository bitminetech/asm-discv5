import ImportedProofs.Discv5OnTalkReq.RISCV64Run

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {xs : List ReqidOut.RISCV64.Access} {ys : Reply.RISCV64.Trace} {v : Machine} {e : Trace}

structure Path (base : Address) (id : Id) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial : Machine)
    (e : Trace) (t z v : Machine) : Prop where
  pre : e.save = (startTrace base initial)
  finish : ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t e.finish
  setup : e.setup = (middle base l id)
  entry : Reply.RISCV64.Entry (childPC base .reply) (response id) c (second p base l id t)
  send : Reply.RISCV64.Execution (childPC base .reply) c (second p base l id t) e.send z
  post : e.restore = (exitTrace initial base)
  memory : v.mem = z.mem

theorem decompose (h : Interface base id c initial) (run : Execution base c initial e v) :
    (∃ t z, Path base id c initial e t z v) ∧
    SendMessage.RISCV64.Returned l initial v ∧ SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
    (∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q) := by
  obtain ⟨u,k,w,z,a,na,call,d,nd,send,f,nf⟩ := run
  have len := sizes base initial l id
  obtain ⟨rfl,pre⟩ := h.origin.run.segment_unique a (len.1.trans na.symm)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨rfl,mid⟩ := path.segment_unique d (len.2.1.trans nd.symm)
  obtain ⟨out,final,mem,abi,data,text⟩ := h.restore call send
  obtain ⟨rfl,post⟩ := f.segment_unique final (nf.trans len.2.2.symm)
  exact ⟨⟨k,z,pre.symm,call,mid.symm,host,send,post,mem⟩,abi,data,text⟩

theorem bounded (h : Interface base id c initial) :
    ∃ t xs w ws, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs ∧ MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (childPC base .reply) .finishMessage) (Reply.RISCV64.first p (childPC base .reply) (second p base l id t) l) w ws ∧
      ∀ e v, Execution base c initial e v → e.steps ≤ 37 + 171 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (childPC base .reply) l.scratch.base)) := by
  have entry := h.origin.enter h.finish
  obtain ⟨t,xs,call,small,unique⟩ := links.finish.termination p (first p base initial l) (childPC base .identifier) entry
  have size := h.origin.args.size
  have fit := h.origin.space.idSize
  rw [size] at small
  obtain ⟨_,w,ws,inner,bound⟩ := links.send.termination p (childPC base .reply) l i (response id) (loan l code) c (second p base l id t) (h.send call).2.2.1
  refine ⟨t,xs,w,ws,call,inner,?_⟩
  intro e v executed
  obtain ⟨u,z,p⟩ := (decompose h executed).1
  obtain ⟨eq,trace⟩ := unique _ _ p.finish
  subst u
  have last := bound _ _ p.send
  have len := sizes base initial l id
  rw [Trace.steps,p.pre,p.setup,p.post,len.1,len.2.1,len.2.2,trace]
  omega

end Discv5.OnTalkReq.RISCV64
