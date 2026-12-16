import ImportedProofs.Discv5PacketEncode.X86_64RegKeep
import ImportedProofs.Discv5PacketEncode.X86_64FieldRun
import ImportedProofs.Discv5PacketEncode.ParentFrame

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem jump_keep (dest ret : Address) : Preserved s (dispatchTo s dest ret) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem field_keep (k : Field) : Preserved s (setupField s k) := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem record_keep (head off len : Address) :
    Preserved s (recordArgs s head off len) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sequence_keep (v : Address) : Preserved s (sequenceArgs s v) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
