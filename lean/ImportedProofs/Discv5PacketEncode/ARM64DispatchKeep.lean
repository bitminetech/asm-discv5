import ImportedProofs.Discv5PacketEncode.ARM64RegKeep
import ImportedProofs.Discv5PacketEncode.ARM64FieldRun
import ImportedProofs.Discv5PacketEncode.ParentFrame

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

theorem jump_keep (dest ret : Address) : Preserved s (dispatchTo s dest ret) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem field_keep (k : Field) : Preserved s (setupField s k) := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem record_keep (head off len : Address) :
    Preserved s (recordArgs s head off len) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sequence_keep (v : Address) : Preserved s (sequenceArgs s v) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
