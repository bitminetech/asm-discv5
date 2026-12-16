import ImportedProofs.Discv5PacketEncode.Octet
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame
import Proofs.Discv5PacketEncodeX86_64Tags
import Proofs.Discv5PacketEncodeX86_64Width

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

variable {xs : List UInt8} {off : Nat}

theorem put_octet (s : Cpu) (next addr b : Val)
    (w : Workspace l f i text)
    (prior : ClearPrefix (byteView s.mem) l i xs)
    (pos : 552 + xs.length = off) (hi : off < 1064) (x : UInt8)
    (dest : addr = l.head + BitVec.ofNat 64 off)
    (val : b.truncate 8 = x.toBitVec) :
    let t := putByte s next addr b
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    ClearPrefix (byteView t.mem) l i (xs ++ [x]) := by
  let t := putByte s next addr b
  apply prior.octet w pos hi
  · rw [← dest,← val]
    exact (store_value s next addr b).1
  · intro q _ away
    rw [← dest] at away
    exact (store_value s next addr b).2 q away

end Discv5.PacketEncode.X86_64
