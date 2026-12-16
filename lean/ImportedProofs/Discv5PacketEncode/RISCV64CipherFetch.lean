import ImportedProofs.Discv5PacketEncode.RISCV64HeaderFetch
import ImportedProofs.Discv5PacketEncode.RISCV64PublicationData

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

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


variable {peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick tick' : Nat}
    {t u v : Machine} {i' : Input} {a' : Authdata}

theorem MaskExecution.fetches_eq {events events'}
    (_left : MaskExecution linked p base stop l f i a text peer tick s events t)
    (_right : MaskExecution linked p base stop l f i' a' text peer' tick' u events' v) :
    fetches (ctrTrace linked s base l.dest l.head f.workingSP ++ [(ctrArgs s base l.dest l.head f.workingSP, siteAt linked Transfer.ctr.site)]) =
      fetches (ctrTrace linked u base l.dest l.head f.workingSP ++ [(ctrArgs u base l.dest l.head f.workingSP, siteAt linked Transfer.ctr.site)]) := by
  simp only [fetches,List.map_append,ctrTrace,List.map_cons,List.map_nil]

theorem SealExecution.fetches_eq {events events'}
    (_left : SealExecution linked p base stop l f i a text peer tick s events t)
    (_right : SealExecution linked p base stop l f i' a' text peer' tick' u events' v) :
    fetches (gcmTrace linked s base l.key l.head l.message.base ++ [(gcmArgs s base l.key l.head l.message.base f.workingSP, siteAt linked Transfer.gcm.site)]) =
      fetches (gcmTrace linked u base l.key l.head l.message.base ++ [(gcmArgs u base l.key l.head l.message.base f.workingSP, siteAt linked Transfer.gcm.site)]) := by
  simp only [fetches,List.map_append,gcmTrace,List.map_cons,List.map_nil]

end Discv5.PacketEncode.RISCV64
