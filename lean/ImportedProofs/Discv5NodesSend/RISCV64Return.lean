import ImportedProofs.Discv5NodesSend.RISCV64Loop

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (fixedRegs)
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

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}
variable {v : Machine} {ys : Reply.RISCV64.Trace}

theorem restore_size (initial : Machine) (base : Address) : (exitTrace initial base).length = 15 := rfl

theorem Interface.replyStep (h : Interface base r c initial) (here : Selected p base r initial r.records.length s) :
    BodyReplay base (link initial) s (replyEvents base) (replyCall s base l.scratch.base (atField l (response r).payload.length)) ∧
    (replyEvents base).length = 4 ∧
    Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall s base l.scratch.base (atField l (response r).payload.length)) ∧
    fixedRegs (replyCall s base l.scratch.base (atField l (response r).payload.length)) = fixedRegs initial ∧
    Parameters l r (childPC base .reply) (sitePC base 46) (replyCall s base l.scratch.base (atField l (response r).payload.length)) ∧
    KeptBytes l i r code (ramView p initial) (ramView p (pushState p initial base 13)) (ramView p (replyCall s base l.scratch.base (atField l (response r).payload.length))) := by
  have o := h.origin
  have atEnd := here
  obtain ⟨u,reach,rfl⟩ := atEnd
  have prior := reach
  obtain ⟨e,ds,walk,len⟩ := prior
  have cur := (h.walked walk).1
  rw [len,assembled_done] at cur
  obtain ⟨_,w⟩ := cur.select (h.testRead _ _ reach)
  rw [exit_target o] at w
  obtain ⟨path,par,fixed,kept⟩ := w.reply o (h.replyRead _ here)
  have entry := establish o.space o.arch par kept.input kept.fields (h.replyMap _ here)
  exact ⟨path,rfl,entry,fixed,par,kept⟩

theorem Interface.restore (h : Interface base r c initial) (here : Selected p base r initial r.records.length t)
    (body : Reply.RISCV64.Execution (childPC base .reply) c (replyCall t base l.scratch.base (atField l (response r).payload.length)) ys v) :
    ∃ u, BodyReplay base (link initial) v (exitTrace initial base) u ∧ u.mem = v.mem ∧
      Returned initial u ∧ SendMessage.Functional l i (ramView p initial) (ramView p u) ∧
      (∀ q, code q → (ramView p u).read8 q = (ramView p initial).read8 q) := by
  have o := h.origin
  obtain ⟨_,_,host,fixed,params,kept⟩ := h.replyStep here
  have ret := links.send.abi p (childPC base .reply) l i (response r) (loan l code) c (replyCall t base l.scratch.base (atField l (response r).payload.length)) host ys v body
  have out := links.send.reference p (childPC base .reply) l i (response r) (loan l code) c (replyCall t base l.scratch.base (atField l (response r).payload.length)) host ys v body
  have race := links.send.concurrency p (childPC base .reply) l i (response r) (loan l code) c (replyCall t base l.scratch.base (atField l (response r).payload.length)) host ys v body
  have preserved : ∀ q, loan l code q → (ramView p v).read8 q = (ramView p (replyCall t base l.scratch.base (atField l (response r).payload.length))).read8 q :=
    race.text
  have save : SameBytes (ramView p (pushState p initial base 13)) (ramView p v) (outer l) :=
    kept.saved.trans ⟨o.space.outer_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  have after : Epilogue base l initial v := ⟨ret.pc.trans (congrArg some params.link),ret.sp.trans params.sp,ret.fixed.trans fixed⟩
  obtain ⟨u,path,eq,abi⟩ := leave o after save
    (h.exit _ here _ _ body)
  have same : (ramView p u) = (ramView p v) := by
    unfold ramView view
    rw [eq]
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out.1
  · rw [same]
    exact text

end Discv5.NodesSend.RISCV64
