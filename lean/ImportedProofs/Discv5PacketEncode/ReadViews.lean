import ImportedProofs.Discv5PacketEncode.Agreement
import ImportedProofs.Discv5PacketEncode.Windows

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)

set_option maxHeartbeats 2200000

variable {m n : Memory} {l : Layout} {i : Input} {a : Authdata} {f : Frame}
    {image : Address → Prop} {slot : Fin 8}

structure ReadViews (m n : Memory) (l : Layout) : Prop where
  fixed : SameBytes m n l.inputArea
  destination : SameBytes m n l.destination
  key : SameBytes m n l.secret
  message : SameBytes m n l.message

theorem Layout.Valid.inputArea_valid (valid : l.Valid i) : l.inputArea.Valid := by
  have span : l.head.toNat + 1064 ≤ 2^64 := valid.header.1
  change l.head.toNat + 528 ≤ 2^64
  omega

theorem Layout.input_subset (l : Layout) (p : Address) (member : l.inputArea.Contains p) :
    l.header.Contains p := by
  change l.head.toNat ≤ p.toNat ∧ p.toNat < l.head.toNat + 528 at member
  change l.head.toNat ≤ p.toNat ∧ p.toNat < l.head.toNat + 1064
  omega

theorem Layout.input_disjoint (l : Layout) (v : l.Valid i) : l.inputArea.Disjoint l.output := by
  have span : l.head.toNat + 1064 ≤ 2^64 := v.header.1
  rintro p ⟨x,y⟩
  change l.head.toNat ≤ p.toNat ∧ p.toNat < l.head.toNat + 528 at x
  have lo : (l.head + 528#64).toNat ≤ p.toNat := y.1
  rw [BitVec.toNat_add] at lo
  change (l.head.toNat + 528) % 2^64 ≤ p.toNat at lo
  omega

theorem InputBytes.preserved (input : InputBytes m l i) (valid : l.Valid i)
    (same : ReadViews m n l) : InputBytes n l i := by
  have h := same.fixed
  refine ⟨(h.word 32 (by simp [Layout.inputArea])).trans input.flag,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.initial_bytes (by rw [Vector.length_toList]; simp [Layout.inputArea]) input.iv
  · exact h.bytes 16 (by rw [Vector.length_toList]; simp [Layout.inputArea]) input.nonce
  · exact fun active => h.bytes 40 (by rw [Vector.length_toList]; simp [Layout.inputArea]) (input.source active)
  · exact fun active => h.bytes 72 (by rw [Vector.length_toList]; simp [Layout.inputArea]) (input.identityNonce active)
  · exact fun active => (h.word 88 (by simp [Layout.inputArea])).trans (input.sequence active)
  · exact fun active => h.bytes 96 (by rw [Vector.length_toList]; simp [Layout.inputArea]) (input.signature active)
  · exact fun active => h.bytes 160 (by rw [Vector.length_toList]; simp [Layout.inputArea]) (input.ephemeralKey active)
  · exact fun active => (h.word 216 (by simp [Layout.inputArea])).trans (input.recordCount active)
  · intro active
    have record : SameBytes m n l.record := h.slice (off := 200) (len := 324) (by simp [Layout.inputArea])
    exact record.list (valid.recordLayout active) le_rfl (input.record active)
  · exact same.destination.initial_bytes (by rw [Vector.length_toList]; simp [Layout.destination]) input.destination
  · exact same.key.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 16) input.key
  · exact same.message.list valid.messageLayout le_rfl input.message

theorem Retained.inputs (keep : Retained l f image slot m.read8 n.read8)
    (w : Workspace l f i image) : ReadViews m n l := by
  refine ⟨⟨w.valid.inputArea_valid,fun p h => keep.header w p (l.input_subset p h)⟩,
    ⟨w.valid.destination.1,fun p h => keep.shared w p (.inr (.inl h))⟩,
    ⟨w.valid.secret.1,fun p h => keep.shared w p (.inr (.inr (.inl h)))⟩,
    ⟨w.valid.message.1,fun p h => keep.shared w p (.inr (.inr (.inr h)))⟩⟩

theorem Retained.arguments (keep : Retained l f image slot m.read8 n.read8)
    (w : Workspace l f i image) (args : Arguments m l i) : Arguments n l i :=
  ⟨args.toInputBytes.preserved w.valid (keep.inputs w),
   ((keep.ranges w).2.1.first w.valid.packetRoom).trans args.capacity⟩

theorem Retained.aad (keep : Retained l f image slot m.read8 n.read8)
    (w : Workspace l f i image) (sizes : Buffers l i a)
    (data : Crypto.HMACSHA256.EncodedByteList m l.output.base (aadList i a)) :
    Crypto.HMACSHA256.EncodedByteList n l.output.base (aadList i a) := by
  have area : SameBytes m n l.output :=
    (keep.ranges w).1.slice (off := 528) (len := 536) (by simp [Layout.header])
  exact area.list sizes.aad le_rfl data

end Discv5.PacketEncode
