import ImportedProofs.Secp256k1Sign.WhoOffer
import ImportedProofs.Secp256k1Sign.WhoInstalled

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2200000
set_option maxRecDepth 34000

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray}

structure Stored (i : Input) (k : SessionKeys) (m n : Memory) : Prop where
  bytes : ∀ b < 112, n.read8 ((chosenSlot i).base + BitVec.ofNat 64 b) =
    SessionPut.payloadByte (payload i k) b
  rest : Changes (held i) m n (chosenSlot i).Contains

theorem chosen_inside (v : i.layout.Valid i.send) : Within (chosenSlot i) i.layout.stateArea :=
  (slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)).trans (session_inside v)

def withCounter (i : Input) (n : Memory) := n.write64 ((chosenSlot i).base + 104) 1

theorem Stored.advance (h : Stored i k m n) (v : i.layout.Valid i.send) :
    Installed i k (withCounter i n) ∧ Changes (held i) m (withCounter i n) (chosenSlot i).Contains := by
  have valid := (chosen_inside v).1
  refine ⟨counter_store h.bytes,?_⟩
  intro q seen off
  apply Eq.trans _ (h.rest q seen off)
  unfold withCounter
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro b eq
  apply off
  have hit := caller_region_contains_offset _ valid (104+b.val) (by change 104+b.val < 112; omega)
  rw [eq]
  simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using hit

theorem Stored.generator (h : Stored i k m n) (v : i.layout.Valid i.send)
    (prior : Generator m i.layout i.send (afterKey i)) :
    Generator (withCounter i n) i.layout i.send (afterKey i) := by
  have slot := slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  have frame := (h.advance v).2
  apply entropy_kept v prior
  intro p seen
  rcases seen with seed|count
  · exact frame p (.inl ((seed_regions v).1.2 p seed))
      (fun hit => (seed_regions v).2.2 p ⟨seed,slot.2 p hit⟩)
  · exact frame p (.inl ((cursor_inside v).2 p count))
      (fun hit => cursor_sessions v p ⟨count,slot.2 p hit⟩)

theorem Stored.scratch (h : Stored i k m n) (v : i.layout.Valid i.send) :
    SameBytes m (withCounter i n) i.layout.scratch := by
  have frame := (h.advance v).2
  exact ⟨v.scratch.1,fun q hit => frame q (.inr hit)
    (fun bad => v.stateScratch q ⟨(chosen_inside v).2 q bad,hit⟩)⟩

theorem Offer.sessions (h : Offer i j pt k sig m) (v : i.layout.Valid i.send)
    (input : i.Valid) (run : Stored i k m n) (sent : Option SendPacket.Send) (idx : Nat) (hi : idx < 256) :
    NodesPack.SlotValue i.layout (withCounter i n) idx ((resendInput i k sent).sessions idx) := by
  obtain ⟨updated,frame⟩ := run.advance v
  exact updated.sessions v input h.consumed.kept frame sent idx hi

theorem Offer.keep (h : Offer i j pt k sig m) (v : i.layout.Valid i.send)
    (init : i.Valid) (w : waiting i = some j)
    (same : ∀ p, held i p → n.read8 p = m.read8 p) : Offer i j pt k sig n := by
  have room := v.room
  have prior := h.consumed.keep v same
  have keys : Within (materialArea i) i.layout.scratch :=
    offset_within (off := 13064) (n := 32) v.scratch.1 (by omega) (by decide)
  have signature : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) v.scratch.1 (by omega) (by decide)
  have point : Within (outgoingPoint i) i.layout.scratch :=
    offset_within (off := 1360) (n := 33) v.scratch.1 (by omega) (by decide)
  refine ⟨prior,prior.kept.cache v init w,
    h.keys.transfer v (fun q hit => same _ (.inr (keys.2 q hit))),?_,?_⟩
  · apply Bytes.transfer h.signature
    intro b hb
    have addr : i.layout.header.base + 96 = (signatureArea i).base := by
      change i.layout.scratch.base + 1200 + 96 = i.layout.scratch.base + 1296
      rw [BitVec.add_assoc]; rfl
    rw [addr]
    exact same _ (.inr (signature.2 _ (caller_region_contains_offset _ signature.1 b
      (by change b < 64; simpa only [Vector.length_toList] using hb))))
  · apply h.point.transfer
    intro b hb
    rw [outgoing_base]
    exact same _ (.inr (point.2 _ (caller_region_contains_offset _ point.1 b
      (by change b < 33; simpa only [Vector.length_toList] using hb))))

end Discv5.OnWhoareyou
