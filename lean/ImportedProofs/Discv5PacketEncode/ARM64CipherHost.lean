import ImportedProofs.Discv5PacketEncode.ARM64CipherState
import ImportedProofs.Discv5PacketEncode.ARM64MaskLoader
import ImportedProofs.Discv5PacketEncode.ARM64SealLoader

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

/-- Immutable mappings and raw access grants. They apply independently
    of the data in the header, stack, message and output buffers. -/
structure CipherHost (p : Children)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop)
    (origin : State) : Prop where
  maskText : ∀ q, maskImage p.ctr q → text q
  sealText : ∀ q, sealImage p.gcm q → text q
  stable : ∀ q, (packetScope l f text).protected q → origin.mem.isLazyFree q = false
  maskLoad : ∀ t, CipherState l f text origin t → MaskLoader p.ctr t
  sealLoad : ∀ t, CipherState l f text origin t → SealLoader p.gcm t

variable {origin : State}

theorem CipherHost.initial (host : CipherHost p l f text origin) :
    CipherState l f text origin origin :=
  .start origin host.stable

end Discv5.PacketEncode.ARM64
