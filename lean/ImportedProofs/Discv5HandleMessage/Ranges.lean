import ImportedProofs.Discv5RequestDispatch.Transfer
import ImportedProofs.Discv5HandleMessage.Placement

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open SendMessage (Within offset_within offsets_apart disjoint_flip)
open Crypto.Baseline (Region Address)
open SendMessage.Layout (atOffset)

variable {dst src : Word} {len : Nat} {d : SendMessage.Input}

/-- Both copy sites stay in scratch. A zero-length identifier may start
    at the end of the active payload, and does not grant a byte there. -/
structure Ranges (l : Layout) (dst src : Word) (len : Nat) : Prop where
  input : Within ⟨src,len⟩ l.scratch
  output : Within ⟨dst,len⟩ l.scratch
  separate : (⟨src,len⟩ : Region).Disjoint ⟨dst,len⟩

theorem Ranges.text {code : Address → Prop} {r : Baseline.Region}
    (h : Ranges l dst src len) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (img : ∀ q, r.Contains q → code q) : r.Disjoint ⟨dst,len⟩ :=
  fun q hit put => free q (img q hit) (h.output.2 q put)

theorem Ranges.area {code : Address → Prop} (h : Ranges l dst src len) (j : Nat) (hj : j < len) :
    Reply.footprint l code (dst + BitVec.ofNat 64 j) :=
  .inr (.inr (.inr (.inr (.inl (h.output.2 _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ h.output.1 _ hj))))))

theorem body_ranges {offset : Nat} {plaintext : ByteArray} {tag : UInt8} (v : l.Valid d)
    (h : Incoming l m plaintext offset) (split : plaintext.data.toList = tag :: body.data.toList)
    (positive : 0 < body.size) :
    Ranges l ((encodedArea l).base + 24#64) (inputStart l offset + 1#64) body.size := by
  obtain ⟨_,fit,bound⟩ := h.bounds
  have len := (h.unpack split).2.2
  have input : Within l.plaintext l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  have src : Within ⟨inputStart l offset + 1#64,body.size⟩ l.plaintext := by
    have area := offset_within input.1 (show offset+1+body.size ≤ 1304 by omega) positive
    simpa only [atOffset,BitVec.ofNat_add,← BitVec.add_assoc,inputStart] using area
  have dst : Within ⟨(encodedArea l).base + 24#64,body.size⟩ (encodedArea l) :=
    offset_within (encoded_inside v).1 (off := 24) (by change 24+body.size ≤ 1304; omega) positive
  have sep : l.plaintext.Disjoint (encodedArea l) :=
    offsets_apart v.scratch.1 (by decide) (by have := v.room; omega) (by decide) (by decide)
  exact ⟨src.trans input,dst.trans (encoded_inside v),dst.right (src.left sep)⟩

theorem id_ranges {q : Word} {id : ByteArray} (v : l.Valid d)
    (h : Identifier l m q body id) (bound : body.size ≤ 1279) (small : id.size ≤ 8) :
    Ranges l (l.scratch.base+64) (OnPong.addr l m q) id.size := by
  by_cases zero : id.size = 0
  · rw [zero]
    have empty (a : Word) : Within ⟨a,0⟩ l.scratch := by
      simp only [Within,Region.Valid,Region.Contains,Nat.add_zero]
      constructor
      · omega
      · intro x hit; omega
    exact ⟨empty _,empty _,by intro z hit; simp [Region.Contains] at hit; omega⟩
  have pos : 0 < id.size := by omega
  have fit := h.extent
  have src : Within ⟨OnPong.addr l m q,id.size⟩ (encodedArea l) := by
    have area := offset_within (encoded_inside v).1
      (off := 24+(OnPong.start m q).toNat) (n := id.size) (by change _ ≤ 1304; omega) pos
    change Within ⟨(encodedArea l).base + BitVec.ofNat 64 (24+(OnPong.start m q).toNat),
      id.size⟩ (encodedArea l) at area
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at area
    have base : (encodedArea l).base + BitVec.ofNat 64 24 = l.scratch.base+9408#64 := by
      change l.scratch.base + 9384#64 + 24#64 = _
      rw [BitVec.add_assoc]; rfl
    rw [base] at area
    exact area
  have dst : Within ⟨l.scratch.base+64,id.size⟩ l.scratch :=
    offset_within v.scratch.1 (off := 64) (by have := v.room; omega) pos
  have sep : (atOffset l.scratch 64 id.size).Disjoint (encodedArea l) :=
    offsets_apart v.scratch.1 (by omega) (by have := v.room; omega) pos (by decide)
  exact ⟨src.trans (encoded_inside v),dst,disjoint_flip (src.right sep)⟩

end Discv5.HandleMessage
