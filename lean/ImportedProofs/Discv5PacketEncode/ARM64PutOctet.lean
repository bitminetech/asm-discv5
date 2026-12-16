import ImportedProofs.Discv5PacketEncode.Octet
import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame
import Proofs.Discv5PacketEncodeARM64Tags
import Proofs.Discv5PacketEncodeARM64Width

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

theorem put_octet (s : State) (b : BitVec 8)
    (w : Workspace l f i text)
    (prior : ClearPrefix s.mem l i xs)
    (pos : 552 + xs.length = off) (hi : off < 1064) (x : UInt8)
    (dest : s.readReg64 .x0 = l.head + BitVec.ofNat 64 off)
    (val : b = x.toBitVec) :
    let t := putByte s b
    BodyFrame l f text s.mem t.mem ∧
    ClearPrefix t.mem l i (xs ++ [x]) := by
  let t := putByte s b
  apply prior.octet w pos hi
  · rw [← dest,← val]
    exact (store_value s b).2.1
  · intro q _ away
    rw [← dest] at away
    change t.mem.read8 q = s.mem.read8 q
    rw [Memory.read8,Memory.read8]
    unfold t
    rw [(store_value s b).2.2.1 q away]

end Discv5.PacketEncode.ARM64
