import ImportedProofs.Discv5PacketEncode.ARM64HeaderField
import ImportedProofs.Discv5PacketEncode.ARM64ClearWidth
import ImportedProofs.Discv5PacketEncode.ARM64CopySite
import Proofs.Discv5PacketEncodeARM64Sealed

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

structure InlineSite (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (text : Address → Prop) (s : State) : Prop where
  valid : Region.Valid ⟨base,624⟩
  mapped : ∀ q, Region.Contains ⟨base,624⟩ q → text q
  rights : DataRights l f (fun q => s.mem.canRead q 1 = true) (fun q => s.mem.canWrite q 1 = true)

theorem InlineSite.store (site : InlineSite base l f text s)
    (w : Workspace l f i text) {off n : Nat} {addr : Address}
    (loc : addr = l.head + BitVec.ofNat 64 off) (limit : off + n ≤ 1064) :
    (∀ j < n, s.mem.canWrite (addr + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ j < n, ¬Region.Contains ⟨base,624⟩ (addr + BitVec.ofNat 64 j)) := by
  have safe (j : Nat) (hj : j < n) :
      (packetScope l f text).exclusive (addr + BitVec.ofNat 64 j) := by
    rw [loc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact w.clear_owned (by omega)
  exact ⟨fun j hj => site.rights.writable _ (safe j hj),
    fun j hj hit => w.separate _ (safe j hj) (.inl (site.mapped _ hit))⟩

end Discv5.PacketEncode.ARM64
