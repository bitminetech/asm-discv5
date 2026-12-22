import ImportedProofs.Secp256k1Sign.WhoStored
import ImportedProofs.Secp256k1Sign.WhoWire

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

structure SessionState (i : Input) (k : SessionKeys) (m : Memory) (count : Address) : Prop where
  generator : Generator m i.layout i.send count
  installed : Installed i k m
  slots : ∀ sent idx, idx < 256 →
    NodesPack.SlotValue i.layout m idx ((resendInput i k sent).sessions idx)
  other : ∀ p, i.layout.stateArea.Contains p → ¬i.layout.cursor.Contains p →
    ¬(chosenSlot i).Contains p → m.read8 p = i.mem.read8 p
  context : SameBytes i.mem m (atOffset i.layout.scratch 0 232)

theorem Offer.installed (h : Offer i j pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (run : Stored i k m n) : SessionState i k (withCounter i n) (afterKey i) := by
  obtain ⟨slot,frame⟩ := run.advance v
  have room := v.room
  have ctx := offset_within (off := 0) (n := 232) v.scratch.1 (by omega) (by decide)
  refine ⟨run.generator v h.consumed.counter,slot,h.sessions v valid run,?_,
    h.consumed.kept.context.trans ((run.scratch v).inside ctx)⟩
  exact fun p inside away off =>
    (frame p (.inl inside) off).trans (h.consumed.kept.state p inside away)

theorem SessionState.transfer (h : SessionState i k m x) (v : i.layout.Valid i.send)
    (g : Generator n i.layout i.send y) (keep : BeforePut i m n) : SessionState i k n y := by
  have table : SameBytes m n i.layout.sessionArea :=
    ⟨(session_inside v).1,fun p hit => keep.state p ((session_inside v).2 p hit)
      (fun bad => cursor_sessions v p ⟨bad,hit⟩)⟩
  have selectedArea : Within (chosenSlot i) i.layout.sessionArea :=
    slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  refine ⟨g,h.installed.kept (table.inside selectedArea),?_,
    fun p inside away off => (keep.state p inside away).trans (h.other p inside away off),
    h.context.trans keep.context⟩
  intro sent idx hi
  obtain ⟨slot,clock,key⟩ := h.slots sent idx hi
  have stable : SameBytes m n (i.layout.slot idx) := table.inside (slot_inside v hi)
  exact ⟨SendMessage.slot_kept stable slot,(stable.word 104 (Nat.le_refl 112)).trans clock,
    (stable.inside (d := i.layout.writeKey idx) (SendMessage.Layout.slot_fields v hi).2.1).initial_bytes
      (by change ((resendInput i k sent).sessions idx).writeKey.toList.length ≤ 16; simp) key⟩

theorem SessionState.message (h : SessionState i k m x) (v : i.layout.Valid i.send)
    (valid : i.Valid) (w : waiting i = some j) : MessageSource i j m := by
  have bound := waiting_bound w
  have full : i.layout.stateArea.bytes = 245392 := rfl
  have slot := offset_within (off := 233136+152*j) (n := 152) v.state.1 (by omega) (by decide)
  have seq := offset_within (off := 104) (n := 8) v.state.1 (by omega) (by decide)
  have ctx : SameBytes i.mem m (⟨i.layout.scratch.base,232⟩ : Region) := by
    simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.context
  have chosen : Within (chosenSlot i) i.layout.sessionArea :=
    slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  refine ⟨⟨slot.1,?_⟩,⟨seq.1,?_⟩,(ctx.word 8 (by change 8+8 ≤ 232; decide)).trans valid.core.state⟩
  · intro q hit
    apply h.other q (slot.2 _ hit)
    · exact fun bad => offsets_apart (off := 144) (n := 8) (other := 233136+152*j) (size := 152)
        v.state.1 (by omega) (by omega) (by decide) (by decide) q ⟨bad,hit⟩
    · exact fun bad => offsets_apart (off := 200112) (n := 112*256) (other := 233136+152*j) (size := 152)
        v.state.1 (by omega) (by omega) (by decide) (by decide) q ⟨chosen.2 _ bad,hit⟩
  · intro q hit
    apply h.other q (seq.2 _ hit)
    · exact fun bad => offsets_apart (off := 104) (n := 8) (other := 144) (size := 8)
        v.state.1 (by decide) (by omega) (by decide) (by decide) q ⟨hit,bad⟩
    · exact fun bad => offsets_apart (off := 104) (n := 8) (other := 200112) (size := 112*256)
        v.state.1 (by decide) (by omega) (by decide) (by decide) q ⟨hit,chosen.2 _ bad⟩

end Discv5.OnWhoareyou
