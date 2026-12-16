import ImportedProofs.Discv5PacketEncode.X86_64DispatchKeep
import ImportedProofs.Discv5PacketEncode.Handoff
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

theorem copy_plain (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer Segment.plain).site s)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (args : SegmentArgs l f i a Segment.plain s)
    (wire : PlainSlots (byteView s.mem) l f i a)
    (rights : CopyRights base p g s (nativeRegion (Segment.plain.inputOwner l f))
      (nativeRegion (Segment.plain.outputOwner l f)) (sitePC base (segmentTransfer Segment.plain).resume)) :
    let u := copyStart base p (segmentTransfer Segment.plain) s
    Path base s [(s,⟨.call (.rel ((segmentTransfer Segment.plain).disp base p)),5⟩)] u ∧
    ∃ t trace, CopyEffect g u t trace ∧ Cursor base calls (segmentTransfer Segment.plain).resume t ∧
      t.regs.rax = Segment.plain.dst l f i a + Segment.plain.count i a ∧ t.regs.rsp = s.regs.rsp ∧ Preserved s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      MaskReady (byteView t.mem) l f i a := by
  have bounds := Segment.loan w.valid w.stack w.header w.packet sizes .plain
  obtain ⟨path,t,tr,effect,resume,endPtr,stack,copied⟩ :=
    segment_copy proof .plain rel start sizes bounds args wire.clearBytes rights
  have keep := copy_frame (l := l) (f := f) (text := text) effect args.1 args.2.2 bounds.target.1 w.stack arch sp
  have body := (WriteFrame.retained (j := 2) keep bounds.target).body_frame w (by decide)
  have jump : Preserved s (copyStart base p (segmentTransfer Segment.plain) s) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,stack,jump.trans (copy_preserved effect),body,
    wire.fill w sizes keep copied⟩

end Discv5.PacketEncode.X86_64
