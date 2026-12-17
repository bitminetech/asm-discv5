import ImportedProofs.Discv5RequestsResend.ARM64Audit
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open PacketEncode (SameBytes)

theorem invoke_node {post : State → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 21) s) (guard : Guard initial s)
    (en : Requirements.ByteEqual.ARM64.Entry (nodeCall initial.pc s))
    (after : ∀ t ys, Requirements.ByteEqual.ARM64.Completed (nodeCall initial.pc s) t ys →
      SameBytes s.mem t.mem l.actions ∧ post t) :
    Total (Step c) (Audit c) (.node j) s post := by
  have path : Replay initial.pc (continuation initial) s (nodeEvents initial.pc) (nodeCall initial.pc s) := by
    exact node_call o.entry (h.cursor o guard)
  constructor
  · obtain ⟨t,ys,run,_⟩ := (ARM64.discv5_equal.equal.termination _ en).1
    exact ⟨_,_,.node path rfl run⟩
  intro e t other
  cases other with
  | node alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.node h rfl en run same,done⟩

theorem invoke_endpoint {post : State → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 26) s) (guard : Guard initial s)
    (en : Requirements.ByteEqual.ARM64.Entry (endpointCall initial.pc s))
    (after : ∀ t ys, Requirements.ByteEqual.ARM64.Completed (endpointCall initial.pc s) t ys →
      SameBytes s.mem t.mem l.actions ∧ post t) :
    Total (Step c) (Audit c) (.endpoint j) s post := by
  have path : Replay initial.pc (continuation initial) s (endpointEvents initial.pc) (endpointCall initial.pc s) := by
    exact endpoint_call o.entry (h.cursor o guard)
  constructor
  · obtain ⟨t,ys,run,_⟩ := (ARM64.discv5_equal.equal.termination _ en).1
    exact ⟨_,_,.endpoint path rfl run⟩
  intro e t other
  cases other with
  | endpoint alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.endpoint h rfl en run same,done⟩

theorem invoke_message {post : State → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 31) s) (guard : Guard initial s)
    (data : Buffer (selectSlot l j) (feed l initial.mem a i j.val) j (wireAt initial.mem l j.val) (messageCall initial.pc s).mem)
    (en : RequestMessage.ARM64.Entry (messageCall initial.pc s))
    (after : ∀ t ys, RequestMessage.ARM64.completed (messageCall initial.pc s) t ys →
      SameBytes s.mem t.mem l.actions ∧ post t) :
    Total (Step c) (Audit c) (.message j) s post := by
  have path : Replay initial.pc (continuation initial) s (messageEvents initial.pc) (messageCall initial.pc s) := by
    exact message_call o.entry (h.cursor o guard)
  constructor
  · obtain ⟨t,ys,run⟩ := (message_total en).1
    exact ⟨_,_,.message path rfl run⟩
  intro e t other
  cases other with
  | message alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.message h data rfl en run same,done⟩

theorem invoke_send {post : State → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 34) s) (guard : Guard initial s)
    (dest : (c j).base = childPC initial.pc .send) (stop : (c j).stop = (sitePC initial.pc 38))
    (en : SendMessage.ARM64.Interface (c j) (sendCall initial.pc s))
    (after : ∀ t ys, SendMessage.ARM64.Execution (c j) (sendCall initial.pc s) ys t →
      Sent (selectSlot l j) ((issue l initial.mem a i j).input) code s.mem t.mem ∧
      SendMessage.ARM64.Protected (c j) (sendCall initial.pc s) ys ∧
      SendMessage.ARM64.RaceFree (c j) (sendCall initial.pc s) t ys ∧ post t) :
    Total (Step c) (Audit c) (.send j) s post := by
  have path : Replay initial.pc (continuation initial) s (sendEvents initial.pc) (sendCall initial.pc s) := by
    exact send_call o.entry (h.cursor o guard)
  constructor
  · obtain ⟨ys,t,run⟩ := (send_total en).1
    exact ⟨_,_,.send path rfl run⟩
  intro e t other
  cases other with
  | send alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨out,safe,race,done⟩ := after _ _ run
    exact ⟨.send h rfl en run dest stop out safe race,done⟩

theorem invoke_nonce {post : State → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.pc 38) s) (guard : Guard initial s)
    (data : s.readReg64 .x0 = l.nonce.base)
    (en : Copy.ARM64.Entry (nonceCall initial.pc s))
    (after : ∀ t ys, Copy.ARM64.Completed (nonceCall initial.pc s) t ys →
      SameBytes s.mem t.mem l.actions ∧ post t) :
    Total (Step c) (Audit c) (.nonce j) s post := by
  have path : Replay initial.pc (continuation initial) s (nonceEvents initial.pc) (nonceCall initial.pc s) := by
    exact nonce_call o.entry (h.cursor o guard)
  constructor
  · obtain ⟨t,ys,run,_⟩ := ARM64.discv5_copy.equal.termination _ en
    exact ⟨_,_,.nonce path rfl run⟩
  intro e t other
  cases other with
  | nonce alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.nonce h data rfl en run same,done⟩


end Discv5.RequestsResend.ARM64
