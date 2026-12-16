import ImportedProofs.Discv5PacketEncode.Octet
import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame
import Proofs.Discv5PacketEncodeRISCV64Tags
import Proofs.Discv5PacketEncodeRISCV64Width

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

variable {xs : List UInt8} {off : Nat}

theorem put_octet (s : Machine) (next addr : Address) (b : BitVec 8)
    (w : Workspace l f i text) (unique : UniqueBacking p l f text)
    (prior : ClearPrefix (ramView p s) l i xs)
    (pos : 552 + xs.length = off) (hi : off < 1064) (x : UInt8)
    (dest : addr = l.head + BitVec.ofNat 64 off)
    (val : b = x.toBitVec) :
    let t := putByte s next (p.physical addr) b
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    ClearPrefix (ramView p t) l i (xs ++ [x]) := by
  let t := putByte s next (p.physical addr) b
  apply prior.octet w pos hi
  have stored := store_value s next (p.physical addr) b
  · rw [← dest,← val]
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0) stored.2.1
  · intro q h away
    have other : p.physical q ≠ p.physical addr := by
      rw [dest]
      intro eq
      exact away (unique _ h _ (w.clear_owned hi) (congrArg BitVec.toNat eq))
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0)
      ((store_value s next (p.physical addr) b).2.2 _ other)

end Discv5.PacketEncode.RISCV64
