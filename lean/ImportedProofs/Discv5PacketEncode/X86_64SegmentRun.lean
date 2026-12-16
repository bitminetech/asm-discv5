import ImportedProofs.Discv5PacketEncode.X86_64FieldRun
import ImportedProofs.Discv5PacketEncode.X86_64PayloadRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

def segmentTransfer : Segment → Transfer
  | .plain => .copyMask
  | .masked => .copyMasked
  | .sealedBody => .copySealed

theorem segment_copy (proof : Equal Copy.X86_64.requirements) (kind : Segment)
    (rel : Relocations base p calls) (start : Cursor base calls (segmentTransfer kind).site s)
    (sizes : Buffers l i a) (bounds : kind.Loan l f i a)
    (args : SegmentArgs l f i a kind s)
    (source : kind.Source (byteView s.mem) l f i a)
    (rights : CopyRights base p g s (nativeRegion (kind.inputOwner l f))
      (nativeRegion (kind.outputOwner l f)) (sitePC base (segmentTransfer kind).resume)) :
    let u := copyStart base p (segmentTransfer kind) s
    Path base s [(s,⟨.call (.rel ((segmentTransfer kind).disp base p)),5⟩)] u ∧
    ∃ t trace, CopyEffect g u t trace ∧ Cursor base calls (segmentTransfer kind).resume t ∧
      t.regs.rax = kind.dst l f i a + kind.count i a ∧ t.regs.rsp = s.regs.rsp ∧ Bytes (byteView t.mem) (kind.dst l f i a) (kind.data i a).data.toList := by
  have target : (segmentTransfer kind).target p = p.copy := by cases kind <;> rfl
  exact payload_run proof rel start target rights args.1 args.2.1 args.2.2
    (Payload.segment sizes bounds source)

end Discv5.PacketEncode.X86_64
