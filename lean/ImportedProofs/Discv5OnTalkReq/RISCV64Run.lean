import ImportedProofs.Discv5OnTalkReq.RISCV64Chain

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

open PacketEncode.RISCV64 (fixedRegs)
variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {xs : List ReqidOut.RISCV64.Access} {ys : Reply.RISCV64.Trace} {v : Machine} {e : Trace}

theorem Interface.send (h : Interface base id c initial) (call : ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs) :
    BodyReplay base (link initial) t (middle base l id) (second p base l id t) ∧
    Parameters l id (childPC base .reply) (sitePC base 22) (second p base l id t) ∧
    Reply.RISCV64.Entry (childPC base .reply) (response id) c (second p base l id t) ∧
    fixedRegs (second p base l id t) = fixedRegs initial := by
  have o := h.origin
  have e := o.enter h.finish
  obtain ⟨back,fixed⟩ := o.after_finish e call
  have out := (finish_bytes o.args e call).1
  have u := parameters (p := p) (id := id) back
  have kept := o.retains e call
  have host := establish o.space o.arch u kept.input kept.fields (h.host _ _ call)
  refine ⟨?_,u,host,(second_fixed p base l id t).trans fixed⟩
  have start := append_empty (h.region _ _ call) back.pc out (h.byte _ _ call)
  have work : (appended p t base (OnTalkReq.destination l id)).regs.get? .x26 = some l.scratch.base :=
    (appended_other p base l id t .x26 (by decide) (by decide) (by decide)).trans back.work
  have last : (appended p t base (OnTalkReq.destination l id)).regs.get? .x10 = some (OnTalkReq.destination l id) :=
    (appended_other p base l id t .x10 (by decide) (by decide) (by decide)).trans out
  exact start.append (reply_call (h.resume _ _ call) (read_put _ _ _) work last (o.aligned .reply)).1

theorem Interface.restore (h : Interface base id c initial) (call : ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs)
    (body : Reply.RISCV64.Execution (childPC base .reply) c (second p base l id t) ys v) :
    ∃ u, BodyReplay base (link initial) v (exitTrace initial base) u ∧ u.mem = v.mem ∧
      SendMessage.RISCV64.Returned l initial u ∧ SendMessage.Functional l i (ramView p initial) (ramView p u) ∧
      (∀ q, code q → (ramView p u).read8 q = (ramView p initial).read8 q) := by
  have o := h.origin
  have kept := o.retains (o.enter h.finish) call
  obtain ⟨_,params,host,fixed⟩ := h.send call
  have ret := links.send.abi p (childPC base .reply) l i (response id) (loan l code) c (second p base l id t) host ys v body
  have out := links.send.reference p (childPC base .reply) l i (response id) (loan l code) c (second p base l id t) host ys v body
  have race := links.send.concurrency p (childPC base .reply) l i (response id) (loan l code) c (second p base l id t) host ys v body
  have preserved : ∀ q, loan l code q → (ramView p v).read8 q = (ramView p (second p base l id t)).read8 q :=
    race.text
  have save : SameBytes (ramView p (pushState p initial base 13)) (ramView p v) (outer l) :=
    kept.saved.trans ⟨o.space.outer_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨u,path,eq,abi⟩ := leave o params ret fixed save
    (h.exit _ _ call _ _ body)
  have same : (ramView p u) = (ramView p v) := by
    unfold ramView view
    rw [eq]
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out.1
  · rw [same]
    exact text

theorem run_whole (h : Interface base id c initial) : ∃ e v, Execution base c initial e v := by
  obtain ⟨u,obs,call,_⟩ := links.finish.termination p (first p base initial l) (childPC base .identifier) (h.origin.enter h.finish)
  obtain ⟨path,_,host,_⟩ := h.send call
  obtain ⟨ev,z,send⟩ := (links.send.termination p (childPC base .reply) l i (response id) (loan l code) c (second p base l id u) host).1
  obtain ⟨w,ret,_⟩ := h.restore call send
  have len := sizes base initial l id
  exact ⟨⟨_,obs,_,ev,_⟩,w,_,u,_,z,h.origin.run,len.1,call,path,len.2.1,send,ret,len.2.2⟩

end Discv5.OnTalkReq.RISCV64
