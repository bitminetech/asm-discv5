import ImportedProofs.Discv5PacketEncode.CopyRegions

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)

/-- A naturally aligned local store, with ownership certified separately
    for every byte in the word. -/
structure OwnedWord (l : Layout) (f : Frame) (addr : Address) : Prop where
  aligned : addr.toNat % 8 = 0
  owned : ∀ j < 8, (packetScope l f (fun _ => False)).exclusive (addr + BitVec.ofNat 64 j)

namespace OwnedWord

variable {l : Layout} {f : Frame} {i : Input} {text : Address → Prop} {off : Nat}
    {r : Region} {addr : Address}

theorem at_offset (valid : r.Valid) (align : r.base.toNat % 8 = 0)
    (owned : ∀ q, r.Contains q → (packetScope l f (fun _ => False)).exclusive q)
    (room : off + 8 ≤ r.bytes) (multiple : off % 8 = 0) :
    OwnedWord l f (r.base + BitVec.ofNat 64 off) := by
  have fits : r.base.toNat + r.bytes ≤ 2^64 := valid
  have small : off < 2^64 := by omega
  have sum : r.base.toNat + off < 2^64 := by omega
  constructor
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sum]
    omega
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact owned _ (caller_region_contains_offset _ valid _ (by omega))

theorem header (w : Workspace l f i text) (room : off + 8 ≤ 1064)
    (align : off % 8 = 0) : OwnedWord l f (l.head + BitVec.ofNat 64 off) :=
  at_offset w.valid.header.1 w.valid.header.2 (fun _ h => .inr (.inl h)) room align

theorem packet (w : Workspace l f i text) {a : Authdata} (sizes : Buffers l i a)
    (room : off + 8 ≤ 24) (align : off % 8 = 0) :
    OwnedWord l f (l.packet.base + BitVec.ofNat 64 off) := by
  have available := sizes.prefix_room.1
  exact at_offset w.valid.packet.1 w.valid.packet.2 (fun _ h => .inr (.inr h)) (by omega) align

theorem stack (w : Workspace l f i text) (room : off + 8 ≤ f.privateSize)
    (align : off % 8 = 0) : OwnedWord l f (f.workingSP + BitVec.ofNat 64 off) := by
  let r : Region := ⟨f.workingSP,f.privateSize⟩
  obtain ⟨loc,aligned,_⟩ := w.stack.call_alignment
  have fit := w.stack.stack_valid
  have split := f.partition.1
  change f.low.toNat + (f.depth + f.linkSize) ≤ 2^64 at fit
  have valid : r.Valid := by change f.workingSP.toNat + f.privateSize ≤ 2^64; omega
  refine at_offset valid (by change f.workingSP.toNat % 8 = 0; omega) ?_ room align
  intro q hit
  left
  change f.workingSP.toNat ≤ q.toNat ∧ q.toNat < f.workingSP.toNat + f.privateSize at hit
  change f.low.toNat ≤ q.toNat ∧ q.toNat < f.low.toNat + (f.depth + f.linkSize)
  omega

theorem separate (word : OwnedWord l f addr) (w : Workspace l f i text)
    {code : Discv5.Baseline.Region} (mapped : ∀ q, code.Contains q → text q) :
    ∀ j < 8, ¬code.Contains (addr + BitVec.ofNat 64 j) :=
  fun j hj hit => w.separate _ (word.owned j hj) (.inl (mapped _ hit))

end OwnedWord

end Discv5.PacketEncode
