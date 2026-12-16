import ImportedProofs.Discv5PacketEncode.ARM64DispatchKeep
import ImportedProofs.Discv5PacketEncode.Handoff
import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame
import ImportedProofs.Discv5PacketEncode.ARM64SegmentRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem copy_plain (proof : Equal Copy.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer Segment.plain).site s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (args : SegmentArgs l f i a Segment.plain s)
    (wire : PlainSlots s.mem l f i a)
    (rights : CopyRights base p s (nativeRegion (Segment.plain.inputOwner l f))
      (nativeRegion (Segment.plain.outputOwner l f))) :
    let u := copyStart base p (segmentTransfer Segment.plain) s
    Path base calls s [(s,.bl ((segmentTransfer Segment.plain).disp base p))] u ∧
    ∃ t trace, CopyEffect u t trace ∧ Cursor base calls (segmentTransfer Segment.plain).resume t ∧
      t.readReg64 .x0 = Segment.plain.dst l f i a + Segment.plain.count i a ∧ t.sp = s.sp ∧ Preserved s t ∧ BodyFrame l f text s.mem t.mem ∧
      MaskReady t.mem l f i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .plain
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    segment_copy proof .plain rel start sizes bounds args wire.clearBytes rights
  have keep := copy_frame (l := l) (f := f) (text := text) effect args.1 args.2.2 bounds.target.1
  have body := (WriteFrame.retained (j := 2) keep bounds.target).body_frame w (by decide)
  have jump : Preserved s (copyStart base p (segmentTransfer Segment.plain) s) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,stack,jump.trans (copy_preserved effect),body,
    wire.fill w sizes keep copied⟩

end Discv5.PacketEncode.ARM64
