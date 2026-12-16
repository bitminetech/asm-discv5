import ImportedProofs.Discv5PacketEncode.WireAppend
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame
import ImportedProofs.Discv5PacketEncode.X86_64SegmentRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem wire_iv (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (fieldSite Field.wireIV) s)
    (head : s.regs.rbx = l.head) (out : s.regs.r14 = l.packet.base)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (wire : WireStart (byteView s.mem) l f i a)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion (Field.wireIV.owner l)) (sitePC base (fieldTransfer Field.wireIV).resume)) :
    let q := setupField s Field.wireIV
    let u := copyStart base p (fieldTransfer Field.wireIV) q
    Path base s (fieldSetupTrace s Field.wireIV ++ [(q,⟨.call (.rel ((fieldTransfer Field.wireIV).disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls (fieldTransfer Field.wireIV).resume t ∧
      t.regs.rax = Field.wireIV.dst l + Field.wireIV.count ∧ t.regs.rsp = s.regs.rsp ∧
      WithIV (byteView t.mem) l f i a := by
  have room := sizes.prefix_room.1
  rw [sizes.clearLen] at room
  have loan := Field.loan w.valid (by omega) .wireIV
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    field_copy proof .wireIV rel start head out trivial w.valid loan wire.input trivial rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,wire.put_iv w sizes ?_ copied⟩
  obtain ⟨_,_,d,_,n,mem,saved⟩ := field_path .wireIV rel start head out trivial
  have fit : Region.Valid ⟨Field.wireIV.dst l,Field.wireIV.count.toNat⟩ := loan.dstValid
  have keep := copy_frame (l := l) (f := f) (text := text) effect d n fit w.stack arch (saved.trans sp)
  rw [mem] at keep
  exact keep

theorem wire_mask (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer Segment.masked).site s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (args : SegmentArgs l f i a Segment.masked s)
    (wire : WithIV (byteView s.mem) l f i a)
    (rights : CopyRights base p g s (nativeRegion (Segment.masked.inputOwner l f))
      (nativeRegion (Segment.masked.outputOwner l f)) (sitePC base (segmentTransfer Segment.masked).resume)) :
    let u := copyStart base p (segmentTransfer Segment.masked) s
    Path base s [(s,⟨.call (.rel ((segmentTransfer Segment.masked).disp base p)),5⟩)] u ∧
    ∃ t trace, CopyEffect g u t trace ∧ Cursor base calls (segmentTransfer Segment.masked).resume t ∧
      t.regs.rax = Segment.masked.dst l f i a + Segment.masked.count i a ∧ t.regs.rsp = s.regs.rsp ∧ PacketPrefix (byteView t.mem) l i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .masked
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    segment_copy proof .masked rel start sizes bounds args wire.mask rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,wire.put_mask w sizes ?_ copied⟩
  exact copy_frame effect args.1 args.2.2 bounds.target.1 w.stack arch sp

theorem wire_body (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer Segment.sealedBody).site s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (args : SegmentArgs l f i a Segment.sealedBody s)
    (wire : PacketPrefix (byteView s.mem) l i a)
    (sealed : EncodedByteList (byteView s.mem) f.ciphertext.base (cipherList i a))
    (rights : CopyRights base p g s (nativeRegion (Segment.sealedBody.inputOwner l f))
      (nativeRegion (Segment.sealedBody.outputOwner l f)) (sitePC base (segmentTransfer Segment.sealedBody).resume)) :
    let u := copyStart base p (segmentTransfer Segment.sealedBody) s
    Path base s [(s,⟨.call (.rel ((segmentTransfer Segment.sealedBody).disp base p)),5⟩)] u ∧
    ∃ t trace, CopyEffect g u t trace ∧ Cursor base calls (segmentTransfer Segment.sealedBody).resume t ∧
      t.regs.rax = Segment.sealedBody.dst l f i a + Segment.sealedBody.count i a ∧ t.regs.rsp = s.regs.rsp ∧ Outputs (byteView t.mem) l i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .sealedBody
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    segment_copy proof .sealedBody rel start sizes bounds args sealed rights
  refine ⟨path,t,tr,effect,resume,endPtr,stack,wire.put_body w sizes ?_ copied⟩
  exact copy_frame effect args.1 args.2.2 bounds.target.1 w.stack arch sp

end Discv5.PacketEncode.X86_64
