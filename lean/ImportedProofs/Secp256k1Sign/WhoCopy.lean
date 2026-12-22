import ImportedProofs.Secp256k1Sign.WhoLoan
import ImportedProofs.Secp256k1Sign.RecordChangeTransfer

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open RecordBuild.Change (ReadByte window)
open SendMessage (Changes Within offsets_apart)

/-- A copy advances the destination cursor. On Sail the frame is indexed
by physical addresses, including for non-identity mappings. -/
structure Copied (physical : Address → Address) (before after : ReadByte)
    (dst src : Address) (n : Nat) : Prop where
  bytes : ∀ j < n, window after dst j = window before src j
  frame : ∀ p, (∀ j < n, physical p ≠ physical (dst + BitVec.ofNat 64 j)) → after p = before p

variable {i : Input} {j : Nat} {m n t : Memory} {dst : Region} {src : Address}
  {physical : Address → Address}

structure Move (i : Input) (m n : Memory) (dst : Region) (src : Address) : Prop where
  bytes : ∀ b < dst.bytes, n.read8 (dst.base + BitVec.ofNat 64 b) = m.read8 (src + BitVec.ofNat 64 b)
  rest : Changes (held i) m n dst.Contains

theorem Copied.move (h : Copied physical m.read8 n.read8 dst.base src dst.bytes)
    (valid : dst.Valid)
    (unique : ∀ a, held i a → ∀ b, dst.Contains b → physical a = physical b → a = b) :
    Move i m n dst src := by
  refine ⟨h.bytes,?_⟩
  intro p hp away
  apply h.frame
  intro b hb eq
  have hit := caller_region_contains_offset dst valid b hb
  exact away ((unique p hp _ hit eq).symm ▸ hit)

theorem Copied.direct (h : Copied id m.read8 n.read8 dst.base src dst.bytes)
    (valid : dst.Valid) : Move i m n dst src :=
  h.move valid (fun _ _ _ _ eq => eq)

structure Ingredients (i : Input) (j : Nat) (m : Memory) : Prop where
  scalar : PacketEncode.Bytes m (keyBuffers i j).scalar (ephemeral i).toList
  peer : ∀ b < 33, m.read8 ((keyBuffers i j).peer + BitVec.ofNat 64 b) =
    i.mem.read8 (request i j + 32 + BitVec.ofNat 64 b)
  challenge : ∀ b < 63, m.read8 ((keyBuffers i j).challenge + BitVec.ofNat 64 b) =
    i.mem.read8 (i.layout.scratch.base + 688 + BitVec.ofNat 64 b)
  localId : PacketEncode.Bytes m i.layout.sourceId.base i.send.localId.toList
  remoteId : PacketEncode.Bytes m (request i j) i.send.peer.toList

set_option maxRecDepth 22000
set_option maxHeartbeats 850000
attribute [local irreducible] ephemeral

theorem Ingredients.move (data : Ingredients i j m) (v : i.layout.Valid i.send)
    (w : waiting i = some j) {off : Nat} (low : 11016 ≤ off) (hi : off ≤ 11048)
    (copy : Move i m n (SendMessage.Layout.atOffset i.layout.scratch off 32) src) :
    Ingredients i j n := by
  have h := loan v w
  have room := v.room
  have dst := SendMessage.offset_within (off := off) (n := 32) v.scratch.1 (by omega) (by decide)
  have same (p) (inside : i.layout.stateArea.Contains p) : n.read8 p = m.read8 p :=
    copy.rest p (.inl inside) (fun hit => v.stateScratch p ⟨inside,dst.2 p hit⟩)
  refine ⟨data.scalar.transfer ?_,?_,?_,data.localId.transfer ?_,data.remoteId.transfer ?_⟩
  · intro b hb
    have hit := caller_region_contains_offset _ h.scalar.1 b
      (by simpa only [Vector.length_toList] using hb)
    exact copy.rest _ (.inr (h.scalar.2 _ hit)) (fun bad =>
      offsets_apart (off := off) (n := 32) (other := 13096) (size := 32) v.scratch.1
        (by omega) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩)
  · intro b hb
    exact (same _ (h.peer.2 _ (caller_region_contains_offset _ h.peer.1 b hb))).trans (data.peer b hb)
  · intro b hb
    have hit := caller_region_contains_offset _ h.salt.1 b hb
    exact (copy.rest _ (.inr (h.salt.2 _ hit)) (fun bad =>
      offsets_apart (off := 688) (n := 63) (other := off) (size := 32) v.scratch.1
        (by omega) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩)).trans (data.challenge b hb)
  · intro b hb
    exact same _ (h.src.2 _ (caller_region_contains_offset _ h.src.1 b
      (by simpa only [Vector.length_toList] using hb)))
  · intro b hb
    exact same _ (h.remote.2 _ (caller_region_contains_offset _ h.remote.1 b
      (by simpa only [Vector.length_toList] using hb)))

theorem concatenate (v : i.layout.Valid i.send) (w : waiting i = some j)
    (data : Ingredients i j m)
    (left : Move i m n (localArea i) i.layout.sourceId.base)
    (right : Move i n t (remoteArea i) (request i j)) : Material i j t := by
  have h := loan v w
  have first := data.move v w (off := 11016) (by decide) (by decide) left
  have last := first.move v w (off := 11048) (by decide) (by decide) right
  refine ⟨last.scalar,last.peer,last.challenge,data.localId.transfer ?_,first.remoteId.transfer ?_⟩
  · intro b hb
    have lt : b < 32 := by simpa only [Vector.length_toList] using hb
    have hit := caller_region_contains_offset _ h.first.1 b lt
    exact (right.rest _ (.inr (h.first.2 _ hit)) (fun bad => h.apart _ ⟨hit,bad⟩)).trans
      (left.bytes b lt)
  · intro b hb
    have lt : b < 32 := by simpa only [Vector.length_toList] using hb
    have moved := right.bytes b lt
    rw [remote_offset i j] at moved
    exact moved

end Discv5.OnWhoareyou
