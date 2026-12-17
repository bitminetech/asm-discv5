import ImportedProofs.Discv5NodesSend.ARM64Loop

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}
variable {v : State} {ys : Reply.ARM64.Trace}

theorem restore_size (initial : State) : (finishTrace initial).length = 7 := rfl

theorem Interface.replyStep (h : Interface r c initial) (here : Selected r initial r.records.length s) :
    Replay initial.pc (continuation initial) s (replyEvents initial.pc) (replyCall initial.pc s) ∧
    (replyEvents initial.pc).length = 4 ∧
    Reply.ARM64.Entry (response r) c (replyCall initial.pc s) ∧
    fixedRegs (replyCall initial.pc s) = fixedRegs initial ∧
    Parameters l r (childPC initial.pc .reply) (sitePC initial.pc 37) (replyCall initial.pc s) ∧
    KeptBytes l i r code initial.mem (pushed initial 6).mem (replyCall initial.pc s).mem := by
  have o := h.origin
  have atEnd := here
  obtain ⟨u,reach,rfl⟩ := atEnd
  have prior := reach
  obtain ⟨e,ds,walk,len⟩ := prior
  have cur := (h.walked walk).1
  rw [len,assembled_done] at cur
  obtain ⟨_,w⟩ := cur.select o (h.testRead _ _ reach)
  rw [exit_target o] at w
  obtain ⟨path,par,fixed,kept⟩ := w.reply o (h.replyRead _ here)
  have entry := establish o.space o.arch par kept.input kept.fields (h.replyMap _ here)
  exact ⟨path,rfl,entry,fixed,par,kept⟩

theorem Interface.restore (h : Interface r c initial) (here : Selected r initial r.records.length t)
    (body : Reply.ARM64.Execution c (replyCall initial.pc t) ys v) :
    ∃ u, Replay initial.pc (continuation initial) v (finishTrace initial) u ∧ u.mem = v.mem ∧
      Returned initial u ∧ SendMessage.Functional l i initial.mem u.mem ∧
      (∀ q, code q → u.mem.read8 q = initial.mem.read8 q) := by
  have o := h.origin
  obtain ⟨_,_,host,fixed,params,kept⟩ := h.replyStep here
  have ret := links.send.abi l i (response r) (loan l code) c (replyCall initial.pc t) host ys v body
  have out := links.send.reference l i (response r) (loan l code) c (replyCall initial.pc t) host ys v body
  have race := links.send.concurrency l i (response r) (loan l code) c (replyCall initial.pc t) host ys v body
  have preserved : ∀ q, loan l code q → v.mem.read8 q = (replyCall initial.pc t).mem.read8 q :=
    race.text
  have save : SameBytes (pushed initial 6).mem v.mem (outer l) :=
    kept.saved.trans ⟨o.space.outer_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  obtain ⟨exec,read⟩ := h.exit _ here _ _ body
  have after : Epilogue l initial v := ⟨ret.pc.trans params.link,ret.sp.trans params.sp,ret.running,ret.fixed.trans fixed⟩
  obtain ⟨u,path,eq,abi⟩ := leave o after save
    (o.loaded text exec) read
  have same : u.mem = v.mem := eq
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out.1
  · rw [same]
    exact text

end Discv5.NodesSend.ARM64
