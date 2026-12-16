import ImportedProofs.Discv5PacketEncode.RISCV64ClearTag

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

theorem clear_size (base : Address) (s : Machine)
    (w : Workspace l f i text) (unique : UniqueBacking p l f text)
    (ok : prepare i = .ok a) (pos : 552 + xs.length = 589)
    (prior : ClearPrefix (ramView p s) l i xs) :
    let t := sizeBytesWritten p s base (l.head + 589#64) (BitVec.ofNat 64 (clear i a).size - 39#64)
    BodyFrame l f text (ramView p s) (ramView p t) ∧
    ClearPrefix (ramView p t) l i
      (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  have first := w.clear_owned (off := 589) (by decide)
  have second := w.clear_owned (off := 590) (by decide)
  have addr : l.head + 589#64 + 1#64 = l.head + 590#64 := by rw [BitVec.add_assoc]; rfl
  have apart : p.physical (l.head + 589#64) ≠ p.physical (l.head + 589#64 + 1#64) := by
    rw [addr]
    intro eq
    have bad := unique _ (.inr first) _ second (congrArg BitVec.toNat eq)
    exact (by decide : (589#64) ≠ 590#64) ((BitVec.add_right_inj _).mp bad)
  obtain ⟨high,low,keep⟩ := sizeBytes_effect p s base (l.head + 589#64)
    (BitVec.ofNat 64 (clear i a).size - 39#64) apart
  rw [addr] at low keep
  refine prior.auth_size w pos ok high low ?_
  intro q h left right
  exact congrArg (fun v : Option (BitVec 8) => v.getD 0) (keep (p.physical q)
    (fun eq => left (unique _ h _ first (congrArg BitVec.toNat eq)))
    (fun eq => right (unique _ h _ second (congrArg BitVec.toNat eq))))

end Discv5.PacketEncode.RISCV64
