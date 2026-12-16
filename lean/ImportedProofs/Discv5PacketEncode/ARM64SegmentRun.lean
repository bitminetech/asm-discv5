import ImportedProofs.Discv5PacketEncode.ARM64FieldRun
import ImportedProofs.Discv5PacketEncode.ARM64PayloadRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

def segmentTransfer : Segment → Transfer
  | .plain => .copyMask
  | .masked => .copyMasked
  | .sealedBody => .copySealed

theorem segment_copy (proof : Equal Copy.ARM64.requirements) (kind : Segment)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer kind).site s)
    (sizes : Buffers l i a) (bounds : kind.Loan l f i a)
    (args : SegmentArgs l f i a kind s)
    (source : kind.Source s.mem l f i a)
    (rights : CopyRights base p s (nativeRegion (kind.inputOwner l f))
      (nativeRegion (kind.outputOwner l f))) :
    let u := copyStart base p (segmentTransfer kind) s
    Path base calls s [(s,.bl ((segmentTransfer kind).disp base p))] u ∧
    ∃ t trace, CopyEffect u t trace ∧ Cursor base calls (segmentTransfer kind).resume t ∧
      t.readReg64 .x0 = kind.dst l f i a + kind.count i a ∧ t.sp = s.sp ∧ Bytes t.mem (kind.dst l f i a) (kind.data i a).data.toList := by
  have target : (segmentTransfer kind).target p = p.copy := by cases kind <;> rfl
  exact payload_run proof rel start target rights args.1 args.2.1 args.2.2
    (Payload.segment sizes bounds source)

end Discv5.PacketEncode.ARM64
