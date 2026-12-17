import ImportedProofs.Discv5RequestsResend.X86_64Audit
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open PacketEncode (SameBytes)

theorem invoke_node {post : Cpu → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 16) s) (guard : Guard initial s)
    (en : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) (nodeCall initial.rip s))
    (after : ∀ t ys, Requirements.ByteEqual.X86_64.Completed (nodeCall initial.rip s) t ys →
      SameBytes (byteView s.mem) (byteView t.mem) l.actions ∧ post t) :
    Total (Step c) (Audit auth c) (.node j) s post := by
  have path : Replay initial.rip (continuation initial) s (nodeEvents initial.rip (l.sp+8#64)) (nodeCall initial.rip s) := by
    have sp : l.sp+8#64 = s.regs.rsp := by rw [← h.sp,BitVec.sub_add_cancel]
    rw [sp]
    exact node_call o.entry (h.cursor o guard) (o.child _)
  constructor
  · obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_equal.equal.termination _ _ en).1
    exact ⟨_,_,.node path rfl run⟩
  intro e t other
  cases other with
  | node alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.node h rfl en run same,done⟩

theorem invoke_endpoint {post : Cpu → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 22) s) (guard : Guard initial s)
    (en : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) (endpointCall initial.rip s))
    (after : ∀ t ys, Requirements.ByteEqual.X86_64.Completed (endpointCall initial.rip s) t ys →
      SameBytes (byteView s.mem) (byteView t.mem) l.actions ∧ post t) :
    Total (Step c) (Audit auth c) (.endpoint j) s post := by
  have path : Replay initial.rip (continuation initial) s (endpointEvents initial.rip (l.sp+8#64)) (endpointCall initial.rip s) := by
    have sp : l.sp+8#64 = s.regs.rsp := by rw [← h.sp,BitVec.sub_add_cancel]
    rw [sp]
    exact endpoint_call o.entry (h.cursor o guard) (o.child _)
  constructor
  · obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_equal.equal.termination _ _ en).1
    exact ⟨_,_,.endpoint path rfl run⟩
  intro e t other
  cases other with
  | endpoint alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.endpoint h rfl en run same,done⟩

theorem invoke_message {post : Cpu → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 28) s) (guard : Guard initial s)
    (data : Buffer (selectSlot l j) (feed l (byteView initial.mem) a i j.val) j (wireAt (byteView initial.mem) l j.val) (byteView (messageCall initial.rip s).mem))
    (en : RequestMessage.X86_64.Entry auth (messageCall initial.rip s))
    (after : ∀ t ys, RequestMessage.X86_64.completed (messageCall initial.rip s) t ys →
      SameBytes (byteView s.mem) (byteView t.mem) l.actions ∧ post t) :
    Total (Step c) (Audit auth c) (.message j) s post := by
  have path : Replay initial.rip (continuation initial) s (messageEvents initial.rip (l.sp+8#64)) (messageCall initial.rip s) := by
    have sp : l.sp+8#64 = s.regs.rsp := by rw [← h.sp,BitVec.sub_add_cancel]
    rw [sp]
    exact message_call o.entry (h.cursor o guard) (o.child _)
  constructor
  · obtain ⟨t,ys,run⟩ := (message_total en).1
    exact ⟨_,_,.message path rfl run⟩
  intro e t other
  cases other with
  | message alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.message h data rfl en run same,done⟩

theorem invoke_send {post : Cpu → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 31) s) (guard : Guard initial s)
    (dest : (c j).base = childPC initial.rip .send) (stop : (c j).stop = (sitePC initial.rip 35))
    (en : SendMessage.X86_64.Interface (c j) (sendCall initial.rip s))
    (after : ∀ t ys, SendMessage.X86_64.Execution (c j) (sendCall initial.rip s) ys t →
      Sent (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) code (byteView s.mem) (byteView t.mem) ∧
      SendMessage.X86_64.Protected (c j) (sendCall initial.rip s) ys ∧
      SendMessage.X86_64.RaceFree (c j) (sendCall initial.rip s) t ys ∧ post t) :
    Total (Step c) (Audit auth c) (.send j) s post := by
  have path : Replay initial.rip (continuation initial) s (sendEvents initial.rip (l.sp+8#64)) (sendCall initial.rip s) := by
    have sp : l.sp+8#64 = s.regs.rsp := by rw [← h.sp,BitVec.sub_add_cancel]
    rw [sp]
    exact send_call o.entry (h.cursor o guard) (o.child _)
  constructor
  · obtain ⟨ys,t,run⟩ := (send_total en).1
    exact ⟨_,_,.send path rfl run⟩
  intro e t other
  cases other with
  | send alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨out,safe,race,done⟩ := after _ _ run
    exact ⟨.send h rfl en run dest stop out safe race,done⟩

theorem invoke_nonce {post : Cpu → Prop} (o : Start l i a code initial)
    (h : Pinned l a code initial j.val (sitePC initial.rip 35) s) (guard : Guard initial s)
    (data : s.regs.rax = l.nonce.base)
    (en : Copy.X86_64.Entry (copyAuthority auth) (nonceCall initial.rip s))
    (after : ∀ t ys, Copy.X86_64.Completed (nonceCall initial.rip s) t ys →
      SameBytes (byteView s.mem) (byteView t.mem) l.actions ∧ post t) :
    Total (Step c) (Audit auth c) (.nonce j) s post := by
  have path : Replay initial.rip (continuation initial) s (nonceEvents initial.rip (l.sp+8#64)) (nonceCall initial.rip s) := by
    have sp : l.sp+8#64 = s.regs.rsp := by rw [← h.sp,BitVec.sub_add_cancel]
    rw [sp]
    exact nonce_call o.entry (h.cursor o guard) (o.child _)
  constructor
  · obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_copy.equal.termination _ _ en).1
    exact ⟨_,_,.nonce path rfl run⟩
  intro e t other
  cases other with
  | nonce alt len run =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨same,done⟩ := after _ _ run
    exact ⟨.nonce h data rfl en run same,done⟩


end Discv5.RequestsResend.X86_64
