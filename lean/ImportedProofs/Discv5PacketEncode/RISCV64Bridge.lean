import ImportedProofs.Discv5PacketEncode.RISCV64CipherFetch
import ImportedProofs.Discv5PacketEncode.RISCV64RaceFree
import ImportedProofs.Discv5PacketEncode.RISCV64Timing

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


def MaskSetup : Prop :=
  ∀ (linked : LinkedImage) (p : Placement) (base stop : Address) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i i' : Input) (a a' : Authdata) (text : Address → Prop)
    (peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick tick' : Nat)
    (s t u v : Machine) {events events'}
    (_left : MaskExecution linked p base stop l f i a text peer tick s events t)
    (_right : MaskExecution linked p base stop l f i' a' text peer' tick' u events' v),
    fetches (ctrTrace linked s base l.dest l.head f.workingSP ++ [(ctrArgs s base l.dest l.head f.workingSP, siteAt linked Transfer.ctr.site)]) =
      fetches (ctrTrace linked u base l.dest l.head f.workingSP ++ [(ctrArgs u base l.dest l.head f.workingSP, siteAt linked Transfer.ctr.site)])

def SealSetup : Prop :=
  ∀ (linked : LinkedImage) (p : Placement) (base stop : Address) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i i' : Input) (a a' : Authdata) (text : Address → Prop)
    (peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick tick' : Nat)
    (s t u v : Machine) {events events'}
    (_left : SealExecution linked p base stop l f i a text peer tick s events t)
    (_right : SealExecution linked p base stop l f i' a' text peer' tick' u events' v),
    fetches (gcmTrace linked s base l.key l.head l.message.base ++ [(gcmArgs s base l.key l.head l.message.base f.workingSP, siteAt linked Transfer.gcm.site)]) =
      fetches (gcmTrace linked u base l.key l.head l.message.base ++ [(gcmArgs u base l.key l.head l.message.base f.workingSP, siteAt linked Transfer.gcm.site)])

end Discv5.PacketEncode.RISCV64
