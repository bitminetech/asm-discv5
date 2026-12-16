import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.AuthFields

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2100000
set_option maxRecDepth 15000

variable {l : Layout} {i : Input} {f : Frame} {image : Address → Prop}
  {m n : Memory} {xs : List UInt8} {off : Nat} {a : Authdata}

theorem Workspace.clear_owned (w : Workspace l f i image) (hi : off < 1064) :
    (packetScope l f image).exclusive (l.head + BitVec.ofNat 64 off) :=
  .inr (.inl (caller_region_contains_offset _ w.valid.header.1 off hi))

theorem ClearPrefix.octet (prior : ClearPrefix m l i xs) (w : Workspace l f i image)
    (pos : 552 + xs.length = off) (hi : off < 1064) (x : UInt8)
    (value : n.read8 (l.head + BitVec.ofNat 64 off) = x.toBitVec)
    (keep : ∀ p, (packetScope l f image).protected p →
      p ≠ l.head + BitVec.ofNat 64 off → n.read8 p = m.read8 p) :
    BodyFrame l f image m n ∧ ClearPrefix n l i (xs ++ [x]) := by
  have fit := (Segment.slice (off := off) (count := 1) w.valid.header.1 hi).1
  have run : WriteFrame l f image m n (clearWrite l off 1) := by
    refine ⟨fit,fun p h _ away => keep p h ?_⟩
    intro eq
    subst p
    exact away (by simpa [clearWrite,Layout.header] using
      caller_region_contains_offset _ fit 0 (by simp))
  refine ⟨run.clear_frame w (by omega) hi,prior.append w pos hi run ?_⟩
  · intro k hk
    have zero : k = 0 := by simp at hk; exact hk
    subst k
    simpa using value

theorem ClearPrefix.auth_size (prior : ClearPrefix m l i xs) (w : Workspace l f i image)
    (pos : 552 + xs.length = 589) (ok : prepare i = .ok a)
    (high : n.read8 (l.head+589#64) = ((BitVec.ofNat 64 (clear i a).size - 39#64) >>> 8).truncate 8)
    (low : n.read8 (l.head+590#64) = (BitVec.ofNat 64 (clear i a).size - 39#64).truncate 8)
    (keep : ∀ p, (packetScope l f image).protected p → p ≠ l.head+589#64 → p ≠ l.head+590#64 →
      n.read8 p = m.read8 p) :
    BodyFrame l f image m n ∧ ClearPrefix n l i (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  have fit := (Segment.slice (off := 589) (count := 2) w.valid.header.1 (by simp [Layout.header])).1
  have run : WriteFrame l f image m n (clearWrite l 589 2) := by
    refine ⟨fit,?_⟩
    intro p h _ away
    apply keep p h
    · intro eq
      subst p
      exact away (by simpa [clearWrite,Layout.header] using caller_region_contains_offset _ fit 0 (by simp))
    · intro eq
      subst p
      have hit := caller_region_contains_offset _ fit 1 (by simp)
      change Region.Contains _ (l.head + 589#64 + 1#64) at hit
      rw [BitVec.add_assoc] at hit
      exact away hit
  exact ⟨run.clear_frame w (by decide) (by decide),
    prior.append w pos (by decide : 589 + 2 ≤ 1064) run (width_content ok rfl high low)⟩

theorem low_flag (i : Input) : i.flag.toBitVec.truncate 8 = (UInt8.ofNat i.flag.toNat).toBitVec :=
  by apply BitVec.eq_of_toNat_eq; rfl

end Discv5.PacketEncode
