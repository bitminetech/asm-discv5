import ImportedProofs.Secp256k1Sign.WhoIV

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

theorem SessionState.sequences (h : SessionState i k m x) (v : i.layout.Valid i.send) :
    m.read64 (i.layout.scratch.base + 224) = remoteSequence i ∧
    m.read64 (i.layout.state + 104) = sequence i := by
  have ctx : SameBytes i.mem m (⟨i.layout.scratch.base,232⟩ : Region) := by
    simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.context
  have full : i.layout.stateArea.bytes = 245392 := rfl
  have seq := offset_within (off := 104) (n := 8) v.state.1 (by omega) (by decide)
  have chosen : Within (chosenSlot i) i.layout.sessionArea :=
    slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  refine ⟨ctx.word 224 (Nat.le_refl 232),PacketEncode.read64_agrees ?_⟩
  intro b hb
  have hit := caller_region_contains_offset _ seq.1 b hb
  apply h.other _ (seq.2 _ hit)
  · exact fun bad => offsets_apart (off := 104) (n := 8) (other := 144) (size := 8)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩
  · exact fun bad => offsets_apart (off := 104) (n := 8) (other := 200112) (size := 112*256)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,chosen.2 _ bad⟩

theorem SessionState.record (h : SessionState i k m x) (v : i.layout.Valid i.send) :
    SameBytes i.mem m (atOffset i.layout.stateArea 184 308) := by
  have full : i.layout.stateArea.bytes = 245392 := rfl
  have r := offset_within (off := 184) (n := 308) v.state.1 (by omega) (by decide)
  have chosen : Within (chosenSlot i) i.layout.sessionArea :=
    slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  refine ⟨r.1,?_⟩
  intro p hit
  apply h.other _ (r.2 _ hit)
  · exact fun bad => offsets_apart (off := 144) (n := 8) (other := 184) (size := 308)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩
  · exact fun bad => offsets_apart (off := 184) (n := 308) (other := 200112) (size := 112*256)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,chosen.2 _ bad⟩

theorem SessionState.record_data (h : SessionState i k m x) (v : i.layout.Valid i.send)
    (input : i.Valid) :
    m.read64 (i.layout.state + 184) = i.mem.read64 (i.layout.state + 184) ∧
    ∀ b < recordSize i, m.read8 (i.layout.state + 192 + BitVec.ofNat 64 b) =
      i.mem.read8 (i.layout.state + 192 + BitVec.ofNat 64 b) := by
  have r := h.record v
  have size := input.record
  refine ⟨r.first (by change 8 ≤ 308; decide),?_⟩
  intro b hb
  have same := r.octet (8+b) (by change 8+b < 308; omega)
  change m.read8 (i.layout.state + 184 + BitVec.ofNat 64 (8+b)) =
    i.mem.read8 (i.layout.state + 184 + BitVec.ofNat 64 (8+b)) at same
  rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc (i.layout.state) 184 8#64] at same
  exact same

theorem record_header_offset (i : Input) :
    recordHeader i = atOffset i.layout.scratch 1400 24 := by
  change (⟨i.layout.scratch.base + 1200 + 200,24⟩ : Region) = _
  rw [BitVec.add_assoc]
  rfl

theorem Nonced.descriptor (h : Nonced i pt sig m) (s : SessionState i k m x)
    (v : i.layout.Valid i.send)
    (eff : SendMessage.HeaderEffect (held i) m n (recordHeader i).base 324 0) :
    SessionState i k n x ∧ Nonced i pt sig n ∧
    PacketEncode.Descriptor n (recordHeader i).base 324 0 := by
  have room := v.room
  have frame := eff.frame.widen (SendMessage.header_inside (record_area v).1 (Nat.le_refl 24))
  rw [record_header_offset] at frame
  obtain ⟨next,u⟩ := s.scratch (off := 1400) (len := 24) v (by decide) (by omega) (by decide) frame
  exact ⟨next,h.keep u (by decide),eff.data⟩

end Discv5.OnWhoareyou
