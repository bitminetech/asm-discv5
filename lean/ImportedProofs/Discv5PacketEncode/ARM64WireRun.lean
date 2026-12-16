import ImportedProofs.Discv5PacketEncode.WireAppend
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

theorem wire_iv (proof : Equal Copy.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (fieldSite Field.wireIV) s)
    (head : s.readReg64 (.gpr 19) = l.head) (out : s.readReg64 (.gpr 23) = l.packet.base)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (wire : WireStart s.mem l f i a)
    (rights : CopyRights base p (s) (nativeRegion l.inputArea) (nativeRegion (Field.wireIV.owner l))) :
    let q := setupField s Field.wireIV
    let u := copyStart base p (fieldTransfer Field.wireIV) q
    Path base calls s (fieldSetupTrace s Field.wireIV ++ [(q,.bl ((fieldTransfer Field.wireIV).disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls (fieldTransfer Field.wireIV).resume t ∧
      t.readReg64 .x0 = Field.wireIV.dst l + Field.wireIV.count ∧ t.sp = s.sp ∧
      WithIV t.mem l f i a := by
  have room := sizes.prefix_room.1
  rw [sizes.clearLen] at room
  have loan := Field.loan w.valid (by omega) .wireIV
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    field_copy proof .wireIV rel start head out trivial w.valid loan wire.input trivial rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,wire.put_iv w sizes ?_ copied⟩
  obtain ⟨_,_,d,_,n,mem,saved⟩ := field_path .wireIV rel start head out trivial
  have fit : Region.Valid ⟨Field.wireIV.dst l,Field.wireIV.count.toNat⟩ := loan.dstValid
  have keep := copy_frame (l := l) (f := f) (text := text) effect d n fit
  rw [mem] at keep
  exact keep

theorem wire_mask (proof : Equal Copy.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer Segment.masked).site s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (args : SegmentArgs l f i a Segment.masked s)
    (wire : WithIV s.mem l f i a)
    (rights : CopyRights base p s (nativeRegion (Segment.masked.inputOwner l f))
      (nativeRegion (Segment.masked.outputOwner l f))) :
    let u := copyStart base p (segmentTransfer Segment.masked) s
    Path base calls s [(s,.bl ((segmentTransfer Segment.masked).disp base p))] u ∧
    ∃ t trace, CopyEffect u t trace ∧ Cursor base calls (segmentTransfer Segment.masked).resume t ∧
      t.readReg64 .x0 = Segment.masked.dst l f i a + Segment.masked.count i a ∧ t.sp = s.sp ∧ PacketPrefix t.mem l i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .masked
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    segment_copy proof .masked rel start sizes bounds args wire.mask rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,wire.put_mask w sizes ?_ copied⟩
  exact copy_frame effect args.1 args.2.2 bounds.target.1

theorem wire_body (proof : Equal Copy.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer Segment.sealedBody).site s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (args : SegmentArgs l f i a Segment.sealedBody s)
    (wire : PacketPrefix s.mem l i a)
    (sealed : EncodedByteList s.mem f.ciphertext.base (cipherList i a))
    (rights : CopyRights base p s (nativeRegion (Segment.sealedBody.inputOwner l f))
      (nativeRegion (Segment.sealedBody.outputOwner l f))) :
    let u := copyStart base p (segmentTransfer Segment.sealedBody) s
    Path base calls s [(s,.bl ((segmentTransfer Segment.sealedBody).disp base p))] u ∧
    ∃ t trace, CopyEffect u t trace ∧ Cursor base calls (segmentTransfer Segment.sealedBody).resume t ∧
      t.readReg64 .x0 = Segment.sealedBody.dst l f i a + Segment.sealedBody.count i a ∧ t.sp = s.sp ∧ Outputs t.mem l i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .sealedBody
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    segment_copy proof .sealedBody rel start sizes bounds args sealed rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,wire.put_body w sizes ?_ copied⟩
  exact copy_frame effect args.1 args.2.2 bounds.target.1

end Discv5.PacketEncode.ARM64
