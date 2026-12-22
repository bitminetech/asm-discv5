import ImportedProofs.Secp256k1Sign.WhoRecordData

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

theorem target_offset (i : Input) :
    recordTarget i = atOffset i.layout.scratch 1424 (recordSize i) := by
  change (⟨i.layout.scratch.base + 1200 + 224,recordSize i⟩ : Region) = _
  rw [BitVec.add_assoc]
  rfl

theorem Nonced.skip (h : Nonced i pt sig m) (skip : older i = false)
    (desc : PacketEncode.Descriptor m (recordHeader i).base 324 0) :
    HandshakeHeader i pt sig m :=
  h.complete (Attachment.skip skip desc)

theorem Nonced.attach (h : Nonced i pt sig m) (s : SessionState i k m x)
    (v : i.layout.Valid i.send) (input : i.Valid) (yes : older i = true)
    (desc : PacketEncode.Descriptor m (recordHeader i).base 324 0)
    (len : SendMessage.WordEffect (held i) m n ((recordHeader i).base + 16)
      (m.read64 (i.layout.state + 184)))
    (copy : Move i n t (recordTarget i) (i.layout.state + 192)) :
    SessionState i k t x ∧ HandshakeHeader i pt sig t := by
  have room := v.room
  rw [(s.record_data v input).1] at len
  have hdr := (SendMessage.WordEffect.header (b := (recordHeader i).base) (k := 2)
    (by decide) len (record_grant v)).2
  have frame := hdr.widen (SendMessage.header_inside (record_area v).1 (Nat.le_refl 24))
  rw [record_header_offset] at frame
  obtain ⟨mid,a⟩ := s.scratch (off := 1400) (len := 24) v (by decide) (by omega) (by decide) frame
  have data := Attachment.copy v input yes desc len (mid.record_data v input).2 copy
  have changed : Changes (held i) n t (atOffset i.layout.scratch 1424 300).Contains := by
    apply copy.rest.widen
    rw [target_offset]
    intro p hit
    exact ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left input.record _)⟩
  obtain ⟨last,b⟩ := mid.scratch (off := 1424) (len := 300) v (by decide) (by omega) (by decide) changed
  exact ⟨last,((h.keep a (by decide)).keep b (by decide)).complete data⟩

theorem HandshakeHeader.keep {off len : Nat} (h : HandshakeHeader i pt sig m)
    (valid : i.Valid) (u : Update i m n off len) (lo : 1724 ≤ off) :
    HandshakeHeader i pt sig n := by
  have room := u.valid.room
  have base : Nonced i pt sig m := ⟨⟨⟨⟨⟨h.signature,h.point⟩,h.flag⟩,h.iv⟩,h.source⟩,h.suffix⟩
  have a := u.outside (other := 1400) (size := 24) (by omega) (by decide) (by omega)
  have b := u.outside (other := 1424) (size := 300) (by omega) (by decide) (by omega)
  rw [← record_header_offset] at a
  apply (base.keep u (by omega)).complete
  refine ⟨a.descriptor (Nat.le_refl 24) h.descriptor,?_⟩
  have dat : Bytes m (recordTarget i).base (attached i).data.toList := h.record
  rw [target_offset] at dat ⊢
  exact b.initial_bytes (by rw [Array.length_toList]; exact record_size valid) dat

end Discv5.OnWhoareyou
