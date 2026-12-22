import ImportedProofs.Secp256k1Sign.WhoCache
import ImportedProofs.Discv5SendMessage.Prelude

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open SendMessage (Changes Within SameField offset_within offsets_apart)
open SendMessage.Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open PacketEncode (SameBytes)
open private state_kept from ImportedProofs.Secp256k1Sign.WhoCarry

set_option maxHeartbeats 1200000
set_option maxRecDepth 28000

variable {i : Input} {j : Nat} {m n t : Memory} {k : SessionKeys}

/-- State outside the random counter and the initial 232 scratch bytes
survive all stages up to SessionPut. -/
structure BeforePut (i : Input) (m n : Memory) : Prop where
  state : ∀ p, i.layout.stateArea.Contains p → ¬ i.layout.cursor.Contains p →
    n.read8 p = m.read8 p
  context : SameBytes m n (atOffset i.layout.scratch 0 232)

theorem BeforePut.trans (l : BeforePut i m n) (r : BeforePut i n t) : BeforePut i m t :=
  ⟨fun p seen away => (r.state p seen away).trans (l.state p seen away),l.context.trans r.context⟩

theorem before_put (v : i.layout.Valid i.send) {off len : Nat} (low : 232 ≤ off)
    (hi : off + len ≤ i.layout.scratch.bytes) (pos : 0 < len)
    (effect : Changes (held i) m n (atOffset i.layout.scratch off len).Contains) :
    BeforePut i m n := by
  have room := v.room
  have sub := offset_within (off := off) (n := len) v.scratch.1 hi pos
  have ctx := offset_within (off := 0) (n := 232) v.scratch.1 (by omega) (by decide)
  refine ⟨fun p inside _ => effect p (.inl inside) (fun hit => v.stateScratch p ⟨inside,sub.2 p hit⟩),
    ctx.1,fun p inside => effect p (.inr (ctx.2 p inside)) ?_⟩
  exact fun hit => offsets_apart (off := 0) (n := 232) (other := off) (size := len)
    v.scratch.1 (by omega) hi (by decide) pos p ⟨inside,hit⟩

theorem before_drawn (v : i.layout.Valid i.send)
    (effect : Changes (held i) i.mem n (keyWrites i)) : BeforePut i i.mem n := by
  have room := v.room
  have ctx := offset_within (off := 0) (n := 232) v.scratch.1 (by omega) (by decide)
  refine ⟨fun p seen away => state_kept v effect seen away,ctx.1,?_⟩
  intro p inside
  apply effect p (.inr (ctx.2 p inside))
  rintro (cursor|scalar|point)
  · exact v.stateScratch p ⟨(SendMessage.Layout.cursor_inside v).2 _ cursor,ctx.2 _ inside⟩
  · exact offsets_apart (off := 0) (n := 232) (other := 13096) (size := 32)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide) p ⟨inside,scalar⟩
  · exact offsets_apart (off := 0) (n := 232) (other := 13128) (size := 33)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide) p ⟨inside,point⟩

theorem BeforePut.cache (h : BeforePut i i.mem m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (w : waiting i = some j) : Cache i j m := by
  have bound := waiting_bound w
  have state : i.layout.stateArea.bytes = 245392 := rfl
  have slot := offset_within (off := 233136 + 152*j) (n := 152) v.state.1 (by omega) (by decide)
  have same : SameBytes i.mem m (RequestDispatch.record i.layout j) :=
    ⟨slot.1,fun p hit => h.state _ (slot.2 _ hit) (fun bad =>
      offsets_apart (off := 144) (n := 8) (other := 233136+152*j) (size := 152)
        v.state.1 (by omega) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩)⟩
  have ctx : SameBytes i.mem m (⟨i.layout.scratch.base,232⟩ : Region) := by
    simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.context
  have peer := valid.peer j w
  refine ⟨(ctx.word 8 (by change 8+8 ≤ 232; decide)).trans valid.core.state,
    (ctx.word 24 (by change 24+8 ≤ 232; decide)).trans valid.core.now,?_,?_,?_⟩
  · intro b hb
    have len : b < i.send.peer.toArray.size := by simpa using hb
    rw [SendMessage.Input.idByte,getElem!_pos i.send.peer.toArray b len]
    exact (same.octet b (by change b < 152; omega)).trans
      (peer.peer b (by simpa only [Vector.length_toList] using hb))
  · intro b hb
    have eq := same.octet (72+b) (by change 72+b < 152; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    rw [SendMessage.Input.endpointByte,dif_pos hb]
    exact eq.trans (peer.endpoint ⟨b,hb⟩)
  · intro idx hi
    have session := SendMessage.Layout.session_inside v
    have all : SameBytes i.mem m i.layout.sessionArea :=
      ⟨session.1,fun p hit => h.state _ (session.2 _ hit)
        (fun bad => SendMessage.Layout.cursor_sessions v p ⟨bad,hit⟩)⟩
    exact SendMessage.slot_kept (all.inside (SendMessage.Layout.slot_inside v hi))
      (valid.core.slots idx hi).1

end Discv5.OnWhoareyou
