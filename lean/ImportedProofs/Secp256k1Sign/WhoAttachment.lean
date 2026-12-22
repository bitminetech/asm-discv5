import ImportedProofs.Secp256k1Sign.WhoEncoder
import ImportedProofs.Secp256k1Sign.WhoSign

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes Descriptor SameBytes)
open SendMessage (WordEffect WordAt HeaderAt HeaderEffect header_effect header_inside
  offset_within offsets_apart)
open SendMessage.Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 40000
set_option maxHeartbeats 2400000

variable {i : Input} {m n r t : Memory} {pub : Vector UInt8 33} {sig : ByteArray}

def recordHeader (i : Input) : Region := ⟨i.layout.header.base + 200#64,24⟩
def recordTarget (i : Input) : Region := ⟨i.layout.header.base + 224#64,recordSize i⟩

structure Attachment (i : Input) (m : Memory) : Prop where
  desc : Descriptor m (recordHeader i).base 324 (attached i).size
  data : Bytes m (recordTarget i).base (attached i).data.toList

theorem Signed.header {rc} (h : Signed i pub m n rc)
    (ok : IDSign.reference (signing i pub) = .ok sig) :
    Bytes n (i.layout.header.base + 96)
      (Vector.ofFn (n := 64) fun b => sig[b.val]!).toList := by
  obtain ⟨size,content⟩ := h.bytes ok
  change Bytes n (i.layout.scratch.base + 1200 + 96) _
  rw [BitVec.add_assoc]
  change Bytes n (signature i) _
  intro b hb
  have bound : b < sig.size := by rw [size]; simpa using hb
  have oct := content b (by simpa using bound)
  simpa only [Vector.getElem_toList,Vector.getElem_ofFn,getElem!_pos sig b bound,
    Array.getElem_toList] using oct

theorem record_area (v : i.layout.Valid i.send) :
    SendMessage.Within (recordHeader i) i.layout.scratch := by
  have space := v.room
  change SendMessage.Within ⟨i.layout.scratch.base + 1200 + 200,24⟩ _
  rw [BitVec.add_assoc]
  exact offset_within (off := 1400) (n := 24) v.scratch.1 (by omega) (by decide)

theorem record_grant (v : i.layout.Valid i.send) :
    ∀ a, HeaderAt (recordHeader i).base a → held i a := by
  have area := record_area v
  exact fun a h => .inr (area.2 _ (header_inside area.1 (Nat.le_refl 24) a h))

theorem empty_record (v : i.layout.Valid i.send)
    (one : WordEffect (held i) m n ((recordHeader i).base + 16) 0)
    (two : WordEffect (held i) n r ((recordHeader i).base + 0) 324)
    (three : WordEffect (held i) r t ((recordHeader i).base + 8) 24) :
    HeaderEffect (held i) m t (recordHeader i).base 324 0 :=
  header_effect (record_grant v) one two three

theorem Attachment.skip (skip : older i = false)
    (desc : Descriptor m (recordHeader i).base 324 0) : Attachment i m := by
  have no : ¬(remoteSequence i).toNat < (sequence i).toNat := of_decide_eq_false skip
  have empty : attached i = .empty := if_neg no
  constructor
  · rw [empty]
    exact desc
  · rw [empty]
    intro b hb
    exact False.elim (Nat.not_lt_zero b hb)

theorem Attachment.copy (v : i.layout.Valid i.send) (valid : i.Valid)
    (olderPeer : older i = true) (desc : Descriptor m (recordHeader i).base 324 0)
    (length : WordEffect (held i) m n ((recordHeader i).base + 16)
      (i.mem.read64 (i.layout.state + 184)))
    (source : ∀ b < recordSize i, n.read8 (i.layout.state + 192 + BitVec.ofNat 64 b) =
      i.mem.read8 (i.layout.state + 192 + BitVec.ofNat 64 b))
    (copy : Move i n t (recordTarget i) (i.layout.state + 192)) :
    Attachment i t := by
  have yes : (remoteSequence i).toNat < (sequence i).toNat := of_decide_eq_true olderPeer
  have att : attached i =
      ⟨(read i (i.layout.state + 192) (recordSize i)).toArray⟩ := if_pos yes
  have size : (attached i).size = recordSize i := by
    rw [att,ByteArray.size,Vector.size_toArray]
  have update := (WordEffect.header (b := (recordHeader i).base) (k := 2) (by decide)
    length (record_grant v)).1
  have cap := update.other 0 (by decide) (by decide)
  have off := update.other 1 (by decide) (by decide)
  have next : Descriptor n (recordHeader i).base 324 (attached i).size := by
    refine ⟨?_,off.trans desc.offset,?_⟩
    · simpa using cap.trans (by simpa using desc.size)
    · rw [size,recordSize,BitVec.ofNat_toNat]
      exact update.atWord
  constructor
  · apply next.preserved
    intro b hb
    have hit := caller_region_contains_offset _ (record_area v).1 b hb
    apply copy.rest _ (.inr ((record_area v).2 _ hit))
    intro inside
    obtain ⟨lo,hi⟩ := inside
    have fit := valid.record
    have space := v.room
    have extent := v.scratch.1
    unfold recordTarget recordHeader SendMessage.Layout.header at lo hi
    simp [atOffset,BitVec.add_assoc,BitVec.toNat_add] at lo hi
    unfold Crypto.Baseline.Region.Valid at extent
    omega
  · rw [att]
    exact read_bytes (i := i) (p := (recordTarget i).base) (q := i.layout.state + 192)
      (len := recordSize i) (fun b hb => (copy.bytes b hb).trans (source b hb))

end Discv5.OnWhoareyou
