import ImportedProofs.Discv5Reply.RISCV64Run

noncomputable section

namespace Discv5.Reply.RISCV64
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

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {c : SendMessage.RISCV64.Context p l i (loan l code)} {xs : List MsgFinish.RISCV64.Access} {ys : List SendMessage.RISCV64.Event} {v : Machine} {e : Trace}

structure Path (base : Address) (c : SendMessage.RISCV64.Context p l i (loan l code)) (initial : Machine)
    (e : Trace) (t z v : Machine) : Prop where
  pre : e.save = (startTrace base initial)
  finish : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t e.finish
  setup : e.setup = (sendEvents base)
  entry : SendMessage.RISCV64.Interface c (sendCall t base l.scratch.base)
  send : SendMessage.RISCV64.Execution c (sendCall t base l.scratch.base) e.send z
  post : e.restore = (exitTrace initial base)
  memory : v.mem = z.mem

theorem decompose (h : Interface base r c initial) (run : Execution base c initial e v) :
    (∃ t z, Path base c initial e t z v) ∧
    SendMessage.RISCV64.Returned l initial v ∧ SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
    (∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q) := by
  obtain ⟨u,k,w,z,a,na,call,d,nd,send,f,nf⟩ := run
  have len := sizes base initial
  obtain ⟨rfl,pre⟩ := h.origin.run.segment_unique a (len.1.trans na.symm)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨rfl,mid⟩ := path.segment_unique d (len.2.1.trans nd.symm)
  obtain ⟨out,final,mem,abi,data,text⟩ := h.restore call send
  obtain ⟨rfl,post⟩ := f.segment_unique final (nf.trans len.2.2.symm)
  exact ⟨⟨k,z,pre.symm,call,mid.symm,host,send,post,mem⟩,abi,data,text⟩

theorem finish_limit (h : Interface base r c initial) (run : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs) :
    xs.length ≤ 9200 := by
  obtain ⟨_,_,_,limit,unique,_⟩ := links.finish.termination p (first p base initial l) (childPC base .finishMessage) (h.origin.enter h.finish)
  rw [(unique _ _ run).2]
  exact limit

/-- The size of the SendMessage budget is determined before SendMessage
    starts. The first call and all local instructions have fixed ceilings. -/
theorem bounded (h : Interface base r c initial) (run : Execution base c initial e v)
    (previous : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs) :
    e.steps ≤ 35 + 9200 + SendMessage.RISCV64.instructionBound c (sendCall t base l.scratch.base) := by
  obtain ⟨u,z,path⟩ := (decompose h run).1
  obtain ⟨_,_,_,_,unique,_⟩ := links.finish.termination p (first p base initial l) (childPC base .finishMessage) (h.origin.enter h.finish)
  have eq := (unique _ _ previous).1.trans (unique _ _ path.finish).1.symm
  subst t
  have small := finish_limit h path.finish
  have bound := (links.send.termination p l i (loan l code) c (sendCall u base l.scratch.base) path.entry).2 _ _ path.send
  have len := sizes base initial
  rw [Trace.steps,path.pre,path.setup,path.post,len.1,len.2.1,len.2.2]
  omega

end Discv5.Reply.RISCV64
