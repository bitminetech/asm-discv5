import ImportedProofs.Discv5HandleMessage.Stage

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open Copy.ARM64 (read_written writeBytes_outside)
open Bucket.ARM64 (write64_outside)
open SendMessage (offset_aligned offsets_apart)
variable {d : SendMessage.Input}

theorem staged_read (l : Layout) (m : Memory) (body : ByteArray) :
    ∀ j < 1304, (staged l m body).read8 ((encodedArea l).base + BitVec.ofNat 64 j) =
      (copied l m body).read8 ((encodedArea l).base + BitVec.ofNat 64 j) := by
  intro j hj
  unfold staged Memory.read8
  rw [write64_outside _ (OnPong.itemsArea l).base ((encodedArea l).base + BitVec.ofNat 64 j) _ (apart (p := l.scratch.base) (a := 9384) (b := 23776)
    (n := 1304) (k := 8) (by decide) (by decide) (by decide) _ ⟨j,hj,rfl⟩)]

theorem staged_word {offset value : Nat} (room : offset+8 ≤ 24)
    (size : body.size ≤ 1279)
    (word : WordAt (stage l m body.size).read8 (encodedArea l).base offset value) :
    WordAt (staged l m body).read8 (encodedArea l).base offset value := by
  apply keep_word word
  intro i hi
  rw [staged_read _ _ _ _ (by omega),BitVec.ofNat_add,← BitVec.add_assoc]
  have sep := apart (p := (encodedArea l).base) (a := offset) (b := 24)
    (n := 8) (k := (nativeBytes body).length) (by omega) (by rw [native_size]; omega) (.inl room)
  unfold copied Memory.read8
  rw [writeBytes_outside _ _ _ _ (sep _ ⟨i,hi,rfl⟩)]

theorem staged_bytes (l : Layout) (m : Memory) (size : body.size ≤ 1279) :
    BytesAt (staged l m body).read8 (encodedArea l).base 24 body := by
  have old : BytesAt (copied l m body).read8 (encodedArea l).base 24 body := by
    apply encoded_iff.mpr
    have eq := read_written (stage l m body.size) ((encodedArea l).base + 24#64) (nativeBytes body)
      (by rw [native_size]; omega)
    rw [native_size] at eq
    exact eq
  intro i
  exact (staged_read l m body _ (by omega)).trans (old i)

theorem staged_body (l : Layout) (m : Memory) (size : body.size ≤ 1279) :
    BytesAt (staged l m body).read8 l.scratch.base 9408 body := by
  intro i
  have atByte := staged_bytes l m size i
  change (staged l m body).read8
    (l.scratch.base + BitVec.ofNat 64 9384 + BitVec.ofNat 64 (24+i.val)) = _ at atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.add_assoc] at atByte
  exact atByte

theorem decoder_valid (v : l.Valid d) (m : Memory) (size : RLPDecode.Site.admits .message body) :
    (decoder l body size).call.valid (staged l m body).read8 := by
  have room := v.room
  have encoded := offset_aligned (off := 9384) (n := 1304) v.scratch (by omega) (by decide) (by decide)
  have items := offset_aligned (off := 23776) (n := 40984) v.scratch (by omega) (by decide) (by decide)
  have small : body.size ≤ 1279 := size.2
  obtain ⟨cap,offset,count⟩ := staged_header l m small
  refine ⟨⟨⟨⟨encoded.1,encoded.2,by change 8 ≤ 1304; decide,staged_word (by decide) small cap⟩,
    by change 24 ≤ 24; decide,by change 24 % 8 = 0; decide,?_,staged_word (by decide) small offset,staged_word (by decide) small count⟩,
    staged_bytes l m small⟩,items.1,items.2,by change 8 ≤ 40984; decide,?_⟩
  · change 24 + 1 * body.size ≤ 1304
    omega
  · exact start_word _ _ 40984 (by decide)

theorem decoder_separate (v : l.Valid d) :
    (encodedArea l).Disjoint (OnPong.itemsArea l) :=
  offsets_apart v.scratch.1 (by decide) (by have := v.room; omega) (by decide) (by decide)

end Discv5.HandleMessage
