import ImportedProofs.Discv5SendMessage.ARM64QueueHost

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.ARM64
variable {base : Address} {prior : State}

theorem queue_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (call : FieldCall prior s l .send base 85 code)
    (args : SendArgs s l) (ok : PacketReady s.mem l i)
    (q : QueueArgs s l i)
    (host : QueueHost l code s) :
    SendPacket.ARM64.Entry i.capacity s := by
  have shape := queue_shape v args ok q
  have ptr : s.sp = l.childSP := call.sp
  have sub := queue_stack v a ptr
  have stack (b) (h : LocalWrite s b) := (Layout.frame_stack v).2 b (sub b h).1
  have act (b) (h : (Action.ARM64.loan s).Contains b) : l.actions.Contains b := by
    rw [shape.buffer] at h
    exact h
  have fits : 192 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have lower : 192 ≤ (s.sp).toNat := by rw [ptr]; exact child_lower v fits
  have align : (s.sp).toNat % 16 = 0 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  have room := (send_bounds v ok).1
  have size : l.scratch.base.toNat + 24 ≤ 2^64 := by omega
  have cap : (Region.mk (Action.ARM64.buffer s) i.capacity).Valid := by
    rw [q.buffer,← v.queue]
    exact v.actions.1
  have used : Action.bufferHeader + Action.ARM64.used s ≤ i.capacity := by
    rw [q.used]
    exact v.capacity
  have aligned : Action.ARM64.used s % 8 = 0 := by rw [q.used]; exact v.aligned.2
  have limit : packetLength s ≤ 1280 := by rw [q.packet]; exact ok.limit
  obtain ⟨away,free⟩ := queue_apart v a sep ptr shape host
  refine ⟨call.running,host.callerImage,host.actionImage,host.zeroImage,host.copyImage,host.codeValid,
    host.codeBelow,lower,align,host.stackRead,host.stackWrite,host.actionStackRead,host.actionStackWrite,
    ?_,limit,shape.validEP,host.endpointRead,host.lengthRead,host.inputRead,?_,host.scratchRead,
    host.countRead,host.capacityRead,?_,?_,cap,q.capacity,used,aligned,?_,away,free,
    host.continuationAligned,host.continuationExec,host.continuationOutside,?_⟩
  · unfold scratch
    rw [shape.work]
    exact room
  · rw [shape.work]
    exact size
  · unfold Action.ARM64.scratchField
    rw [shape.work]
    exact (send_bounds v ok).2.2.1
  · rw [q.buffer]
    exact v.actions.2
  · rw [← v.queue]
    exact host.bufferWrite
  · intro j hj
    have clear := sep _ (host.resume j hj)
    exact ⟨fun h => clear (.inl (stack _ (.inl h))),fun h => clear (.inl (stack _ (.inr h))),
      fun h => clear (.inr (.inr (.inr (act _ h))))⟩

end Discv5.SendMessage.ARM64
