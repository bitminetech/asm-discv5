import ImportedProofs.Discv5PacketEncode.RISCV64ChildCost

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

def copyKey (linked : LinkedImage) (base : Address) (f : Discv5.PacketEncode.Frame)
    (k : Transfer) (dst src len : Address) : ChildKey :=
  .copy (base + (-3216 : Address)) dst src len.toNat (some f.workingSP) (sitePC linked base k.resume)

def sequenceKey (linked : LinkedImage) (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) : ChildKey :=
  .sequence (l.head + 607#64) 8 (some f.workingSP) (sitePC linked base 99)

theorem copy_key (linked : LinkedImage) (base : Address) {k : Transfer} {dst src len : Address}
    (d : s.regs.get? .x10 = some (dst)) (r : s.regs.get? .x11 = some (src))
    (n : s.regs.get? .x12 = some (len)) (sp : s.regs.get? .x2 = some f.workingSP)
    (ops : LocalTrace) (tr : List Copy.RISCV64.Access) :
    (BlockTrace.copy ops (copyStart linked base k s) tr).childKey =
      copyKey linked base f k dst src len := by
  simp [BlockTrace.childKey,copyStart,dispatchTo,copyKey,pointer,sourcePointer,count,
    Copy.RISCV64.link,read_put_other,read_put,d,r,n,sp]

theorem sequence_key (linked : LinkedImage) (base : Address)
    (d : s.regs.get? .x10 = some (l.head + 607#64)) (n : s.regs.get? .x12 = some (8#64))
    (sp : s.regs.get? .x2 = some f.workingSP)
    (ops : LocalTrace) (tr : List StoreBE.RISCV64.Access) :
    (BlockTrace.sequence ops (sequenceStart linked base s) tr).childKey =
      sequenceKey linked base l f := by
  simp [BlockTrace.childKey,sequenceStart,dispatchTo,sequenceKey,pointer,count,
    Copy.RISCV64.link,read_put_other,read_put,d,n,sp]

end Discv5.PacketEncode.RISCV64
