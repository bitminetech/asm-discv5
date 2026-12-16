import ImportedProofs.Discv5PacketEncode.ARM64ClearTag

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

variable {xs : List UInt8} {off : Nat}

theorem clear_size (s : State)
    (w : Workspace l f i text)
    (dst : s.readReg64 .x0 = l.head + 589#64)
    (hi : s.readReg64 (.gpr 10) = (BitVec.ofNat 64 (clear i a).size - 39#64) >>> 8)
    (lo : s.readReg64 (.gpr 9) = (BitVec.ofNat 64 (clear i a).size - 39#64))
    (ok : prepare i = .ok a) (pos : 552 + xs.length = 589)
    (prior : ClearPrefix s.mem l i xs) :
    let t := sizeBytesWritten s
    BodyFrame l f text s.mem t.mem ∧
    ClearPrefix t.mem l i
      (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  obtain ⟨high,low,keep⟩ := sizeBytes_effect hi lo
  have second : s.readReg64 .x0 + 1 = l.head + 590#64 := by
    rw [dst,BitVec.add_assoc]
    rfl
  rw [dst] at high
  rw [second] at low keep
  rw [dst] at keep
  refine prior.auth_size w pos ok high low ?_
  intro q _ left right
  rw [Memory.read8,Memory.read8,keep q left right]

end Discv5.PacketEncode.ARM64
