import ImportedProofs.Discv5PacketEncode.RISCV64DispatchKeep
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame
import ImportedProofs.Discv5PacketEncode.RISCV64SegmentRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem copy_plain (proof : Equal Copy.RISCV64.requirements)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base (segmentTransfer Segment.plain).site))
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (inject : UniqueBacking p l f text)
    (args : SegmentArgs l f i a Segment.plain s)
    (wire : PlainSlots (ramView p s) l f i a)
    (rights : CopyRights linked p base s (nativeRegion (Segment.plain.inputOwner l f))
      (nativeRegion (Segment.plain.outputOwner l f)) (segmentTransfer Segment.plain)) :
    let u := copyStart linked base (segmentTransfer Segment.plain) s
    BodyReplay linked base stop s [(s,siteAt linked (segmentTransfer Segment.plain).site)] u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (segmentTransfer Segment.plain).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (Segment.plain.dst l f i a + Segment.plain.count i a) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Preserved s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      MaskReady (ramView p t) l f i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .plain
  obtain ⟨path,t,tr,effect,resume,img,endPtr,stack,copied⟩ :=
    segment_copy proof .plain start pc sizes bounds args wire.clearBytes rights
  have addr : pointer s = Segment.plain.dst l f i a := by rw [pointer,args.1]; rfl
  have countEq : count s = Segment.plain.count i a := by rw [count,args.2.2]; rfl
  have keep := copy_frame (l := l) (f := f) (text := text) (base := base) (p := p) effect addr countEq bounds.target.1 inject
    (fun b h => .inl ((w.stack.area_address 2).2.2 b (bounds.target.2 b h)))
  have body := (WriteFrame.retained (j := 2) keep bounds.target).body_frame w (by decide)
  have jump : Preserved s (copyStart linked base (segmentTransfer Segment.plain) s) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,img,endPtr,stack,jump.trans (copy_preserved effect),body,
    wire.fill w sizes keep copied⟩

end Discv5.PacketEncode.RISCV64
