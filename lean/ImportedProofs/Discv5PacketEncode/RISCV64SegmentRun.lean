import ImportedProofs.Discv5PacketEncode.RISCV64FieldRun
import ImportedProofs.Discv5PacketEncode.RISCV64PayloadRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}


variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

def segmentTransfer : Segment → Transfer
  | .plain => .copyMask
  | .masked => .copyMasked
  | .sealedBody => .copySealed

theorem segment_copy (proof : Equal Copy.RISCV64.requirements) (kind : Segment)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base (segmentTransfer kind).site))
    (sizes : Buffers l i a) (bounds : kind.Loan l f i a)
    (args : SegmentArgs l f i a kind s)
    (source : kind.Source (ramView p s) l f i a)
    (rights : CopyRights linked p base s (nativeRegion (kind.inputOwner l f))
      (nativeRegion (kind.outputOwner l f)) (segmentTransfer kind)) :
    let u := copyStart linked base (segmentTransfer kind) s
    BodyReplay linked base stop s [(s,siteAt linked (segmentTransfer kind).site)] u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (segmentTransfer kind).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (kind.dst l f i a + kind.count i a) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Bytes (ramView p t) (kind.dst l f i a) (kind.data i a).data.toList := by
  have target : (segmentTransfer kind).offset linked = -3216 := by cases kind <;> rfl
  exact payload_run proof start pc target rights args.1 args.2.1 args.2.2
    (Payload.segment sizes bounds source)

end Discv5.PacketEncode.RISCV64
