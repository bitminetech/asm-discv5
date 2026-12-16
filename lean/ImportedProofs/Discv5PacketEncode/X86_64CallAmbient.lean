import ImportedProofs.Discv5PacketEncode.X86_64Ambient
import ImportedProofs.Discv5PacketEncode.X86_64ClearExtras
import ImportedProofs.Discv5PacketEncode.X86_64SeqRun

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

theorem field_entry_ambient (s : Cpu) (k : Field) :
    Ambient s (copyStart base p (fieldTransfer k) (setupField s k)) := by
  cases k <;> rfl

theorem protocol_entry_ambient (s : Cpu) :
    Ambient s (copyStart base p Transfer.copyProtocol (protocolArgs s)) := by
  rfl

theorem record_entry_ambient (s : Cpu) (l : Layout) :
    Ambient s (copyStart base p Transfer.copyRecord (recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount)) := by
  rfl

theorem sequence_entry_ambient (s : Cpu) (v : Address) :
    Ambient s (sequenceStart base p (sequenceArgs s v)) := by
  rfl

end Discv5.PacketEncode.X86_64
