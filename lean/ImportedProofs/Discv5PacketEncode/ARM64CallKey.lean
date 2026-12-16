import ImportedProofs.Discv5PacketEncode.ARM64ChildCost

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

def copyKey (base : Address) (p : Children) (f : Discv5.PacketEncode.Frame)
    (k : Transfer) (dst src len : Address) : ChildKey :=
  .copy p.copy dst src len.toNat f.workingSP (sitePC base k.resume)

def sequenceKey (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) : ChildKey :=
  .sequence (l.head + 607#64) 8 f.workingSP (sitePC base 92)

theorem copy_key (base : Address) (p : Children) {k : Transfer} {dst src len : Address}
    (d : s.readReg64 .x0 = dst) (r : s.readReg64 .x1 = src)
    (n : s.readReg64 .x2 = len) (sp : s.sp = f.workingSP)
    (ops : LocalTrace) (tr : List Copy.ARM64.Observation) :
    (BlockTrace.copy ops (copyStart base p k s) tr).childKey =
      copyKey base p f k dst src len := by
  change ChildKey.copy p.copy (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2).toNat
    s.sp (sitePC base k.resume) = _
  rw [d,r,n,sp]
  rfl

theorem sequence_key (base : Address) (p : Children)
    (d : s.readReg64 .x0 = l.head + 607#64) (n : s.readReg64 .x2 = 8#64)
    (sp : s.sp = f.workingSP)
    (ops : LocalTrace) (tr : List StoreBE.ARM64.Observation) :
    (BlockTrace.sequence ops (sequenceStart base p s) tr).childKey =
      sequenceKey base l f := by
  change ChildKey.sequence (s.readReg64 .x0) (s.readReg64 .x2).toNat
    s.sp (sitePC base 92) = _
  rw [d,n,sp]
  rfl

end Discv5.PacketEncode.ARM64
