import ImportedProofs.Discv5HandleMessage.Loans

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

open SendMessage (Within offset_within)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {q : Word} {d : SendMessage.Input} {n : Memory}
  {code : Address → Prop} {id : ByteArray} {src : Word}

structure WordSlot (l : Layout) (q : Word) : Prop where
  inside : Within ⟨q,8⟩ l.scratch
  apart : ∀ k < 8, ¬ProtectedByte l (q + BitVec.ofNat 64 k)

theorem encoded_slot (v : l.Valid d) {k : Nat} (fit : k+8 ≤ 1304) :
    WordSlot l ((encodedArea l).base + BitVec.ofNat 64 k) := by
  have slot : Within ⟨(encodedArea l).base + BitVec.ofNat 64 k,8⟩ (encodedArea l) :=
    offset_within (encoded_inside v).1 (off := k) fit (by decide)
  refine ⟨slot.trans (encoded_inside v),?_⟩
  intro j hj hit
  exact (hit.safe v).2.1 (slot.2 _ (caller_region_contains_offset _ slot.1 j hj))

theorem encoded_base (v : l.Valid d) : WordSlot l (encodedArea l).base := by
  have h := encoded_slot v (k := 0) (by decide)
  rw [BitVec.add_zero] at h
  exact h

theorem items_slot (v : l.Valid d) : WordSlot l (OnPong.itemsArea l).base := by
  have out := items_inside v
  have slot : Within ⟨(OnPong.itemsArea l).base,8⟩ (OnPong.itemsArea l) := by
    have h := offset_within out.1 (off := 0) (n := 8) (by change _ ≤ 40984; decide) (by decide)
    simpa [Layout.atOffset] using h
  refine ⟨slot.trans out,?_⟩
  intro j hj hit
  exact (hit.safe v).2.2 (slot.2 _ (caller_region_contains_offset _ slot.1 j hj))

theorem id_slot (v : l.Valid d) {k : Nat} (fit : k+8 ≤ 16) :
    WordSlot l ((idArea l).base + BitVec.ofNat 64 k) := by
  have slot : Within ⟨(idArea l).base + BitVec.ofNat 64 k,8⟩ (idArea l) :=
    offset_within (id_inside v).1 (off := k) fit (by decide)
  refine ⟨slot.trans (id_inside v),?_⟩
  intro j hj hit
  exact (hit.safe v).1 (slot.2 _ (caller_region_contains_offset _ slot.1 j hj))

theorem id_base (v : l.Valid d) : WordSlot l (l.scratch.base+64#64) := by
  have h := id_slot v (k := 0) (by decide)
  rw [BitVec.add_zero] at h
  exact h

theorem id_count (v : l.Valid d) : WordSlot l (l.scratch.base+72#64) := by
  have h := id_slot v (k := 8) (by decide)
  change WordSlot l (l.scratch.base+64#64+8#64) at h
  rw [BitVec.add_assoc] at h
  exact h

theorem body_retains (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (path : RequestDispatch.Copied l code ((encodedArea l).base+24#64) src body.size m n) :
    Retained l m n := by
  have small : body.size ≤ 1279 := size.2
  exact copy_retains v path (.inr (offset_within (encoded_inside v).1 (off := 24)
    (by change 24 + body.size ≤ 1304; omega) size.1))

theorem id_retains (v : l.Valid d) (small : id.size ≤ 8)
    (path : RequestDispatch.Copied l code (l.scratch.base+64) src id.size m n) :
    Retained l m n := by
  apply copy_retains v path
  left
  have area := (id_base v).inside.1
  have fit : (l.scratch.base+64#64).toNat+8 ≤ 2^64 := area
  refine ⟨?_,?_⟩
  · change (l.scratch.base+64#64).toNat+id.size ≤ 2^64
    omega
  · intro z hit
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by change id.size ≤ 16; omega) _)⟩

end Discv5.HandleMessage
