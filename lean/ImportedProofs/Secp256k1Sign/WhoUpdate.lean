import ImportedProofs.Secp256k1Sign.WhoSession

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset cursor_inside seed_regions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

variable {i : Input} {m n t : Memory} {k : SessionKeys} {x y : Address}
  {off len other size : Nat} {stack : Region}

/-- Only the generator counter and the specified scratch span may change. -/
structure Update (i : Input) (m n : Memory) (off len : Nat) : Prop where
  valid : i.layout.Valid i.send
  lo : 232 ≤ off
  hi : off + len ≤ i.layout.scratch.bytes
  pos : 0 < len
  frame : Changes (held i) m n
    (fun q => i.layout.cursor.Contains q ∨ (atOffset i.layout.scratch off len).Contains q)

theorem Update.outside (h : Update i m n off len) (fit : other + size ≤ i.layout.scratch.bytes)
    (nonempty : 0 < size) (apart : off + len ≤ other ∨ other + size ≤ off) :
    SameBytes m n (atOffset i.layout.scratch other size) := by
  have v := h.valid
  have area := offset_within (off := other) (n := size) v.scratch.1 fit nonempty
  refine ⟨area.1,?_⟩
  intro q hq
  apply h.frame q (.inr (area.2 _ hq))
  rintro (cursor|hit)
  · exact v.stateScratch q ⟨(cursor_inside v).2 _ cursor,area.2 _ hq⟩
  · rcases apart with early|late
    · exact offsets_apart v.scratch.1 early fit h.pos nonempty q ⟨hit,hq⟩
    · exact offsets_apart v.scratch.1 late h.hi nonempty h.pos q ⟨hq,hit⟩

theorem Update.before (h : Update i m n off len) : BeforePut i m n := by
  have v := h.valid
  have room := v.room
  have dst := offset_within (off := off) (n := len) v.scratch.1 h.hi h.pos
  refine ⟨?_,h.outside (by omega) (by decide) (.inr h.lo)⟩
  intro q seen away
  exact h.frame q (.inl seen) (fun hit =>
    hit.elim away (fun bad => v.stateScratch q ⟨seen,dst.2 q bad⟩))

theorem Update.resume (h : Update i m n off len) (s : SessionState i k m x)
    (cursor : n.read64 i.layout.cursor.base = y) : SessionState i k n y := by
  have v := h.valid
  obtain ⟨key,apart,_⟩ := seed_regions v
  refine s.transfer v ⟨?_,cursor⟩ h.before
  intro b
  have hit := caller_region_contains_offset _ key.1 b.val b.isLt
  exact (h.before.state _ (key.2 _ hit) (fun bad => apart _ ⟨hit,bad⟩)).trans (s.generator.seed b)

theorem SessionState.scratch (h : SessionState i k m x) (v : i.layout.Valid i.send)
    (lo : 232 ≤ off) (hi : off + len ≤ i.layout.scratch.bytes) (pos : 0 < len)
    (effect : Changes (held i) m n (atOffset i.layout.scratch off len).Contains) :
    SessionState i k n x ∧ Update i m n off len := by
  have step : Update i m n off len := ⟨v,lo,hi,pos,effect.widen (fun _ hit => .inr hit)⟩
  refine ⟨step.resume h (Eq.trans (PacketEncode.read64_agrees ?_) h.generator.cursor),step⟩
  intro b hb
  have count := cursor_inside v
  have hit := count.2 _ (caller_region_contains_offset _ count.1 b hb)
  have dst := offset_within (off := off) (n := len) v.scratch.1 hi pos
  exact effect _ (.inl hit) (fun bad => v.stateScratch _ ⟨hit,dst.2 _ bad⟩)

theorem SessionState.draw {d : Sample} (h : SessionState i k m (d.before i))
    (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (eff : d.Effect i (held i) stack m n) :
    SessionState i k n (d.next i) ∧ Update i m n d.offset d.size := by
  have room := v.room
  have bound := d.bounds
  have step : Update i m n d.offset d.size := by
    refine ⟨v,by cases d <;> decide,by omega,bound.2.1,?_⟩
    intro q seen away
    exact eff.frame q seen (fun hit => hit.elim (off_stack v sub seen) away)
  exact ⟨step.resume h eff.cursor,step⟩

theorem SessionState.source (h : SessionState i k m x) (v : i.layout.Valid i.send) (input : i.Valid) :
    Bytes m i.layout.sourceId.base i.send.localId.toList := by
  have full : i.layout.stateArea.bytes = 245392 := rfl
  have src := offset_within (off := 72) (n := 32) v.state.1 (by omega) (by decide)
  have chosen : Within (chosenSlot i) i.layout.sessionArea :=
    SendMessage.Layout.slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  apply input.core.source.transfer
  intro b hb
  have hit := caller_region_contains_offset _ src.1 b (by change b < 32; simpa using hb)
  apply h.other _ (src.2 _ hit)
  · exact fun bad => offsets_apart (off := 72) (n := 32) (other := 144) (size := 8)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩
  · exact fun bad => offsets_apart (off := 72) (n := 32) (other := 200112) (size := 112*256)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,chosen.2 _ bad⟩

end Discv5.OnWhoareyou
