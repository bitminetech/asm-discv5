import ImportedProofs.Discv5PacketEncode.Workspace

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)

variable {l : Layout} {f : Frame} {i : Input} {image : Address → Prop}
    {α : Type} {before after : Address → α} {slot : Fin 8}

/-- The caller may rely on all of its protected bytes outside the child's
    deepest frame, the call link and the designated output buffer. -/
structure Retained (l : Layout) (f : Frame) (image : Address → Prop) (slot : Fin 8)
    (before after : Address → α) : Prop where
  same : ∀ p, (packetScope l f image).protected p → ¬f.gcm.Contains p →
    ¬f.childLink.Contains p → ¬(f.area slot).Contains p → after p = before p

theorem Retained.mask (v : f.Valid)
    (stable : ∀ p, (packetScope l f image).protected p → ¬f.ctr.Contains p →
      ¬f.masked.Contains p → after p = before p) :
    Retained l f image 3 before after := by
  refine ⟨fun p h offStack offLink => stable p h ?_⟩
  exact fun hit => (v.ctr_inside.2 p hit).elim offStack offLink

theorem Retained.seal
    (stable : ∀ p, (packetScope l f image).protected p → ¬f.gcm.Contains p →
      ¬f.ciphertext.Contains p → after p = before p) :
    Retained l f image 4 before after :=
  ⟨fun p h offStack _ => stable p h offStack⟩

theorem Retained.nonstack (ret : Retained l f image slot before after)
    (w : Workspace l f i image) (p : Address)
    (hp : (packetScope l f image).protected p) (away : ¬f.stack.Contains p) :
    after p = before p :=
  ret.same p hp (fun h => away ((w.stack.area_address 0).2.2 _ h))
    (fun h => away ((w.stack.area_address 1).2.2 _ h))
    (fun h => away ((w.stack.area_address slot).2.2 _ h))

theorem Retained.shared (ret : Retained l f image slot before after)
    (w : Workspace l f i image) (p : Address)
    (hp : (packetScope l f image).shared p) : after p = before p :=
  ret.nonstack w p (.inl hp) (fun on => w.stack_shared p on hp)

theorem Retained.header (ret : Retained l f image slot before after)
    (w : Workspace l f i image) (p : Address) (hp : l.header.Contains p) :
    after p = before p :=
  ret.nonstack w p (.inr (.inr (.inl hp))) (fun on => w.header p ⟨on,hp⟩)

theorem Retained.packet (ret : Retained l f image slot before after)
    (w : Workspace l f i image) (p : Address) (hp : l.packet.Contains p) :
    after p = before p :=
  ret.nonstack w p (.inr (.inr (.inr hp))) (fun on => w.packet p ⟨on,hp⟩)

theorem Retained.area (ret : Retained l f image slot before after)
    (v : f.Valid) {j : Fin 8} (hi : 2 ≤ j.val) (other : j ≠ slot)
    (p : Address) (hp : (f.area j).Contains p) : after p = before p :=
  ret.same p (.inr (.inl ((v.area_address j).2.2 p hp)))
    (fun h => v.area_disjoint (j := j) (k := 0) (by omega) p ⟨hp,h⟩)
    (fun h => v.area_disjoint (j := j) (k := 1) (by omega) p ⟨hp,h⟩)
    (fun h => v.area_disjoint other p ⟨hp,h⟩)

theorem Retained.before_link (ret : Retained l f image slot before after)
    {original : Address → α} (initial : ∀ p, ¬f.childLink.Contains p → before p = original p) :
    Retained l f image slot original after :=
  ⟨fun p h deep link off => (ret.same p h deep link off).trans (initial p link)⟩

end Discv5.PacketEncode
