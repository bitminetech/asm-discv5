import ImportedProofs.Discv5NodesSend.X86_64Loop

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}
variable {v : Cpu} {ys : Reply.X86_64.Trace}

theorem restore_size (initial : Cpu) : (finishTrace initial).length = 8 := rfl

theorem Interface.replyStep (h : Interface auth r c initial) (here : Selected r initial r.records.length s) :
    Replay initial.rip (continuation initial) s (replyEvents initial.rip (stack initial).base) (replyCall initial.rip s) ∧
    (replyEvents initial.rip (stack initial).base).length = 4 ∧
    Reply.X86_64.Entry auth (response r) c (replyCall initial.rip s) ∧
    fixedRegs (replyCall initial.rip s) = fixedRegs initial ∧
    Parameters l r (childPC initial.rip .reply) (sitePC initial.rip 36) (replyCall initial.rip s) ∧
    KeptBytes l i r code (byteView initial.mem) (byteView (frameState initial).mem) (byteView (replyCall initial.rip s).mem) := by
  have o := h.origin
  have atEnd := here
  obtain ⟨u,reach,rfl⟩ := atEnd
  have prior := reach
  obtain ⟨e,ds,walk,len⟩ := prior
  have cur := (h.walked walk).1
  rw [len,assembled_done] at cur
  obtain ⟨_,w⟩ := cur.select o
  rw [exit_target o] at w
  obtain ⟨path,par,fixed,kept⟩ := w.reply o
  have entry := establish o.space o.arch par kept.input kept.fields (h.replyMap _ here)
  exact ⟨path,rfl,entry,fixed,par,kept⟩

theorem Interface.restore (h : Interface auth r c initial) (here : Selected r initial r.records.length t)
    (body : Reply.X86_64.Execution c (replyCall initial.rip t) ys v) :
    ∃ u, Replay initial.rip (continuation initial) v (finishTrace initial) u ∧ u.mem = v.mem ∧
      Returned initial u ∧ SendMessage.Functional l i (byteView initial.mem) (byteView u.mem) ∧
      (∀ q, code q → (byteView u.mem).read8 q = (byteView initial.mem).read8 q) := by
  have o := h.origin
  obtain ⟨_,_,host,fixed,params,kept⟩ := h.replyStep here
  have ret := links.send.abi auth l i (response r) (loan l code) c (replyCall initial.rip t) host ys v body
  have out := links.send.reference auth l i (response r) (loan l code) c (replyCall initial.rip t) host ys v body
  have race := links.send.concurrency auth l i (response r) (loan l code) c (replyCall initial.rip t) host ys v body
  have preserved : ∀ q, loan l code q → (byteView v.mem).read8 q = (byteView (replyCall initial.rip t).mem).read8 q :=
    race.text
  have save : SameBytes (byteView (frameState initial).mem) (byteView v.mem) (outer l) :=
    kept.saved.trans ⟨o.space.outer_valid,fun q hit => preserved q (.inr hit)⟩
  have text : ∀ q, code q → (byteView v.mem).read8 q = (byteView initial.mem).read8 q :=
    fun q hit => (preserved q (.inl hit)).trans (kept.image q hit)
  have after : Epilogue l initial v := by
    refine ⟨ret.pc.trans params.link,?_,ret.running,ret.fixed.trans fixed⟩
    rw [ret.sp,params.sp,← o.sp,BitVec.sub_add_cancel]
  obtain ⟨u,path,eq,abi⟩ := leave o after save
    (o.loaded text)
  have same : (byteView u.mem) = (byteView v.mem) := congrArg byteView eq
  refine ⟨u,path,eq,abi,?_,?_⟩
  · rw [same]
    exact kept.stable.result out.1
  · rw [same]
    exact text

end Discv5.NodesSend.X86_64
