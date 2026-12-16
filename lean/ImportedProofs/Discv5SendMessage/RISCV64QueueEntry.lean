import ImportedProofs.Discv5SendMessage.RISCV64QueueHost

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.RISCV64
variable {base : Address} {prior : Machine}

theorem queue_entry (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (call : FieldCall p prior s l .send base 97 code)
    (args : SendArgs s l) (ok : PacketReady (ramView p s) l i)
    (q : QueueArgs s p l i)
    (host : QueueHost l code p (childPC base .send) s) :
    SendPacket.RISCV64.Entry p i.capacity s (childPC base .send) := by
  have shape := queue_shape v args ok q
  have ptr : stackPointer s = l.childSP := by unfold stackPointer; rw [call.sp]; rfl
  have sub := queue_stack v a ptr
  have stack (b) (h : PrivateStack s b) := (Layout.frame_stack v).2 b (sub b h).1
  have act (b) (h : (Action.RISCV64.bufferLoan p s).Contains b) : l.actions.Contains b := by
    rw [shape.buffer] at h
    exact h
  have fits : 224 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have lower : 224 ≤ (stackPointer s).toNat := by rw [ptr]; exact child_lower v fits
  have align : (stackPointer s).toNat % 16 = 0 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  have room := (send_bounds v ok).1
  have size : l.scratch.base.toNat + 24 ≤ 2^64 := by omega
  have cap : (Region.mk (Action.RISCV64.buffer p s) i.capacity).Valid := by
    rw [q.buffer,← v.queue]
    exact v.actions.1
  have used : Action.bufferHeader + Action.RISCV64.used p s ≤ i.capacity := by
    rw [q.used]
    exact v.capacity
  have aligned : Action.RISCV64.used p s % 8 = 0 := by rw [q.used]; exact v.aligned.2
  have limit : packetLength p s ≤ 1280 := by rw [q.packet]; exact ok.limit
  have ret : link s = sitePC base 97 := by unfold link; rw [call.link]; rfl
  have data (b) (h : ReadOnly p s b) : inputByte l b := by
    rcases h with u|t|w|r
    · exact shape.slot b u
    · exact shape.target b t
    · exact shape.header b w
    · exact shape.payload b r
  refine ⟨host.platform,call.pc,host.alignment,host.callerValid,host.callerLoaded,host.actionValid,
    host.actionLoaded,host.zeroValid,host.zeroLoaded,host.copyValid,host.copyLoaded,host.codeBelow,
    by rw [ptr]; exact call.sp,align,lower,?_,?_,by rw [shape.work]; exact args.1,
    by rw [shape.work]; exact size,by rw [shape.work]; exact room,limit,
    by rw [shape.work]; exact v.scratch.2,by rw [shape.ep]; exact args.2,shape.validEP,cap,
    by rw [q.buffer]; exact v.actions.2,q.capacity,used,aligned,by rw [ret]; exact call.link,
    host.linkAligned,host.linkExecutable,⟨host.linkOutside,?_⟩,host.saved⟩
  · intro b h
    exact ⟨fun t => (sep.text b (host.text b t)).1 (stack b h),
      fun r => (data b r).stack v (stack b h),fun w => v.stackActions b ⟨stack b h,act b w⟩⟩
  · intro b w
    exact ⟨fun t => sep b (host.text b t) (.inr (.inr (.inr (act b w)))),
      fun r => (data b r).actions v (act b w)⟩
  · rintro (st|buf)
    · exact (sep.text _ host.resume).1 (stack _ st)
    · exact sep _ host.resume (.inr (.inr (.inr (act _ buf))))

end Discv5.SendMessage.RISCV64
