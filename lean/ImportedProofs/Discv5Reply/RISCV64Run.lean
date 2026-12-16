import ImportedProofs.Discv5Reply.RISCV64Chain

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

open PacketEncode.RISCV64 (fixedRegs)
variable {c : SendMessage.RISCV64.Context p l i (loan l code)} {xs : List MsgFinish.RISCV64.Access} {ys : List SendMessage.RISCV64.Event} {v : Machine}

theorem Interface.send (h : Interface base r c initial) (call : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs) :
    BodyReplay base (link initial) t (sendEvents base) (sendCall t base l.scratch.base) ∧
    Parameters l (childPC base .send) (sitePC base 20) (sendCall t base l.scratch.base) ∧
    SendMessage.RISCV64.Interface c (sendCall t base l.scratch.base) ∧
    fixedRegs (sendCall t base l.scratch.base) = fixedRegs initial := by
  have o := h.origin
  have e := o.enter h.finish
  obtain ⟨back,fixed⟩ := o.after_finish e call
  have u := parameters o.space.reply back
  have kept := o.retains e call
  have host := establish o.space o.arch h.target h.returnPC u o.input kept (h.host _ _ call)
  refine ⟨?_,u,host,(second_fixed base l t).trans fixed⟩
  exact second_run back (h.region _ _ call) (o.aligned .send)

theorem Interface.restore (h : Interface base r c initial) (call : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs)
    (body : SendMessage.RISCV64.Execution c (sendCall t base l.scratch.base) ys v) :
    ∃ u, BodyReplay base (link initial) v (exitTrace initial base) u ∧ u.mem = v.mem ∧
      SendMessage.RISCV64.Returned l initial u ∧ SendMessage.Functional l i (ramView p initial) (ramView p u) ∧
      (∀ q, code q → (ramView p u).read8 q = (ramView p initial).read8 q) := by
  have o := h.origin
  have kept := o.retains (o.enter h.finish) call
  obtain ⟨_,params,host,fixed⟩ := h.send call
  have ret := links.send.abi p l i (loan l code) c (sendCall t base l.scratch.base) host ys v body
  have out := links.send.reference p l i (loan l code) c (sendCall t base l.scratch.base) host ys v body
  have race := links.send.concurrency p l i (loan l code) c (sendCall t base l.scratch.base) host ys v body
  have preserved : ∀ q, loan l code q → (ramView p v).read8 q = (ramView p (sendCall t base l.scratch.base)).read8 q :=
    race.text
  have save : SameBytes (ramView p (pushState p initial base 13)) (ramView p v) (upper l) :=
    kept.saved.trans ⟨o.space.upper_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨u,path,eq,abi⟩ := leave o params ret fixed save
    (h.exit _ _ call _ _ body)
  have same : (ramView p u) = (ramView p v) := by
    unfold ramView view
    rw [eq]
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out
  · rw [same]
    exact text

theorem run_whole (h : Interface base r c initial) : ∃ e v, Execution base c initial e v := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination p (first p base initial l) (childPC base .finishMessage) (h.origin.enter h.finish)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨ev,z,send⟩ := (links.send.termination p l i (loan l code) c (sendCall u base l.scratch.base) host).1
  obtain ⟨w,ret,_⟩ := h.restore call send
  have len := sizes base initial
  exact ⟨⟨_,obs,_,ev,_⟩,w,_,u,_,z,h.origin.run,len.1,call,path,len.2.1,send,ret,len.2.2⟩

end Discv5.Reply.RISCV64
