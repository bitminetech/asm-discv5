import ImportedProofs.Discv5PacketEncode.ARM64Ambient
import ImportedProofs.Discv5PacketEncode.ARM64ClearExtras
import ImportedProofs.Discv5PacketEncode.ARM64SeqRun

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem field_entry_ambient (s : State) (k : Field) :
    Ambient s (copyStart base p (fieldTransfer k) (setupField s k)) := by
  cases k <;> exact ⟨rfl,rfl,.refl _⟩

theorem protocol_entry_ambient (s : State) :
    Ambient s (copyStart base p Transfer.copyProtocol (protocolArgs s base)) := by
  exact ⟨rfl,rfl,.refl _⟩

theorem record_entry_ambient (s : State) (l : Layout) :
    Ambient s (copyStart base p Transfer.copyRecord (recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount)) := by
  exact ⟨rfl,rfl,.refl _⟩

theorem sequence_entry_ambient (s : State) (v : Address) :
    Ambient s (sequenceStart base p (sequenceArgs s v)) := by
  exact ⟨rfl,rfl,.refl _⟩

end Discv5.PacketEncode.ARM64
