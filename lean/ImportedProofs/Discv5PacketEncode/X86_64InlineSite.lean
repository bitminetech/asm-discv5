import ImportedProofs.Discv5PacketEncode.X86_64HeaderField
import ImportedProofs.Discv5PacketEncode.X86_64ClearWidth
import ImportedProofs.Discv5PacketEncode.X86_64CopySite
import Proofs.Discv5PacketEncodeX86_64Sealed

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

structure InlineSite (base : Address) (g : Grants) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (text : Address → Prop) : Prop where
  valid : Region.Valid ⟨base,extent⟩
  mapped : ∀ q, Region.Contains ⟨base,extent⟩ q → text q
  rights : DataRights l f g.readable g.writable

theorem InlineSite.store (site : InlineSite base g l f text)
    (w : Workspace l f i text) {off n : Nat} {addr : Address}
    (loc : addr = l.head + BitVec.ofNat 64 off) (limit : off + n ≤ 1064) :
    (∀ j < n, g.writable (addr + BitVec.ofNat 64 j)) ∧
    (∀ j < n, ¬Region.Contains ⟨base,extent⟩ (addr + BitVec.ofNat 64 j)) := by
  have safe (j : Nat) (hj : j < n) :
      (packetScope l f text).exclusive (addr + BitVec.ofNat 64 j) := by
    rw [loc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact w.clear_owned (by omega)
  exact ⟨fun j hj => site.rights.writable _ (safe j hj),
    fun j hj hit => w.separate _ (safe j hj) (.inl (site.mapped _ hit))⟩

end Discv5.PacketEncode.X86_64
