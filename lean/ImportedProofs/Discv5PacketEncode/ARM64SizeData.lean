import ImportedProofs.Discv5PacketEncode.ARM64GuardData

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

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


theorem sizing_data {len message cap : Address}
    (size : s.readReg64 (.gpr 9) = len)
    (source : s.readReg64 (.gpr 22) = l.message.base)
    (output : s.readReg64 (.gpr 23) = l.packet.base) :
    localData (sizingTrace base s message cap) =
      sizingOperands l (s.readReg64 (.gpr 24)) len message := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  have hm : a.readReg64 (.gpr 22) = l.message.base := source
  have ho : c.readReg64 (.gpr 23) = l.packet.base :=
    (total_result a message).2.2.1.trans output
  have same : a.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := rfl
  have hs : localData (headerTrace s) = [] := rfl
  have ls : localData (limitTrace b) = [] := rfl
  have needed : bytesNeeded s message = wireTotal (s.readReg64 (.gpr 24)) (len+39#64) message := by
    unfold bytesNeeded headerSize
    rw [size]
  simp only [sizingTrace,sizingOperands,needed]
  split <;> simp only [localData_append]
  · rw [hs,ls,total_data (l := l) hm,same]
  · rw [hs,ls,total_data (l := l) hm,same,capacity_data (l := l) ho]

end Discv5.PacketEncode.ARM64
