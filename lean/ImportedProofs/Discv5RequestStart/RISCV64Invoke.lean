import ImportedProofs.Discv5RequestStart.RISCV64Audit
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open PacketEncode (SameBytes)

theorem invoke_clear {post : Machine → Prop} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 31) s) (guard : Guard p base initial s)
    (en : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base))
    (after : ∀ t ys, Zero.RISCV64.Completed (childPC base .zero) (clearCall s base (record l j.val).base) t ys →
      SameBytes (ramView p s) (ramView p t) l.actions ∧ post t) :
    Total (Step c) (Audit c) (.clear j) s post := by
  have path : BodyReplay base (link initial) s (clearEvents base) (clearCall s base (record l j.val).base) := by
    exact (clear_call guard h.pc h.slot (o.aligned _)).1
  constructor
  · obtain ⟨t,ys,run,_⟩ := RISCV64.discv5_zero.equal.termination _ _ _ _ en
    exact ⟨_,_,.clear path rfl run⟩
  intro e t other
  cases other with
  | clear alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.clear h rfl en run same,done⟩

theorem invoke_node {post : Machine → Prop} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 34) s) (guard : Guard p base initial s)
    (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nodeCall s base (record l j.val).base a.node))
    (after : ∀ t ys, Copy.RISCV64.Call (childPC base .copy) (nodeCall s base (record l j.val).base a.node) t ys →
      SameBytes (ramView p s) (ramView p t) l.actions ∧ post t) :
    Total (Step c) (Audit c) (.node j) s post := by
  have path : BodyReplay base (link initial) s (nodeEvents base) (nodeCall s base (record l j.val).base a.node) := by
    exact (node_call guard h.pc h.slot h.peer (o.aligned _)).1
  constructor
  · obtain ⟨t,ys,run,_⟩ := (RISCV64.discv5_copy.equal.termination _ _ _ en).1
    exact ⟨_,_,.node path rfl run⟩
  intro e t other
  cases other with
  | node alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.node h rfl en run same,done⟩

theorem invoke_message {post : Machine → Prop} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 57) s) (guard : Guard p base initial s)
    (data : Buffer (selectSlot l j) i j (message l a (ramView p initial)) (ramView p (messageCall s base l.scratch.base (record l j.val).base)))
    (en : RequestMessage.RISCV64.Entry p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message))
    (after : ∀ t ys, RequestMessage.RISCV64.Completed (childPC base .message) (messageCall s base l.scratch.base (record l j.val).base) t ys →
      SameBytes (ramView p s) (ramView p t) l.actions ∧ post t) :
    Total (Step c) (Audit c) (.message j) s post := by
  have path : BodyReplay base (link initial) s (messageEvents base) (messageCall s base l.scratch.base (record l j.val).base) := by
    exact (message_call guard h.pc h.work h.slot (o.aligned _)).1
  constructor
  · obtain ⟨t,ys,run⟩ := (message_total en).1
    exact ⟨_,_,.message path rfl run⟩
  intro e t other
  cases other with
  | message alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.message h data rfl en run same,done⟩

theorem invoke_send {post : Machine → Prop} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 60) s) (guard : Guard p base initial s)
    (dest : (c j).base = childPC base .send) (stop : (c j).stop = (sitePC base 64))
    (en : SendMessage.RISCV64.Interface (c j) (sendCall s base l.scratch.base (record l j.val).base))
    (after : ∀ t ys, SendMessage.RISCV64.Execution (c j) (sendCall s base l.scratch.base (record l j.val).base) ys t →
      Sent (selectSlot l j) (packet l a i (ramView p initial)) code (ramView p s) (ramView p t) ∧
      SendMessage.RISCV64.Protected (c j) (sendCall s base l.scratch.base (record l j.val).base) ys ∧
      SendMessage.RISCV64.RaceFree (c j) (sendCall s base l.scratch.base (record l j.val).base) t ys ∧ post t) :
    Total (Step c) (Audit c) (.send j) s post := by
  have path : BodyReplay base (link initial) s (sendEvents base) (sendCall s base l.scratch.base (record l j.val).base) := by
    exact (send_call guard h.pc h.work h.slot (o.aligned _)).1
  constructor
  · obtain ⟨ys,t,run⟩ := (send_total en).1
    exact ⟨_,_,.send path rfl run⟩
  intro e t other
  cases other with
  | send alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨out,safe,race,done⟩ := after _ _ run
    exact ⟨.send h rfl en run dest stop out safe race,done⟩

theorem invoke_nonce {post : Machine → Prop} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 64) s) (guard : Guard p base initial s)
    (data : s.regs.get? .x10 = some l.nonce.base)
    (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base))
    (after : ∀ t ys, Copy.RISCV64.Call (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) t ys →
      SameBytes (ramView p s) (ramView p t) l.actions ∧ post t) :
    Total (Step c) (Audit c) (.nonce j) s post := by
  have path : BodyReplay base (link initial) s (nonceEvents base) (nonceCall s base l.nonce.base (record l j.val).base) := by
    exact (nonce_call guard h.pc data h.slot (o.aligned _)).1
  constructor
  · obtain ⟨t,ys,run,_⟩ := (RISCV64.discv5_copy.equal.termination _ _ _ en).1
    exact ⟨_,_,.nonce path rfl run⟩
  intro e t other
  cases other with
  | nonce alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.nonce h data rfl en run same,done⟩


end Discv5.RequestStart.RISCV64
