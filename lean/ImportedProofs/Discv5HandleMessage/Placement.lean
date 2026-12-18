import ImportedProofs.Discv5HandleMessage.Buffers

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

open Crypto.Baseline (Region Authority)
open SendMessage (offset_within Within disjoint_flip)
variable {d : SendMessage.Input} {auth : Authority} {pl : Rlp.Baseline.Placement}

theorem encoded_inside (v : l.Valid d) : Within (encodedArea l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem items_inside (v : l.Valid d) : Within (OnPong.itemsArea l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem decoder_readable (v : l.Valid d) (admitted : RLPDecode.Site.admits .message body)
    {q : Word} (read : (decoder l body admitted).call.inputReadable q ∨
      (decoder l body admitted).call.headerReadable q) :
    l.scratch.Contains q := by
  have small : body.size ≤ 1279 := admitted.2
  rcases read with h | h
  · apply (encoded_inside v).2
    rcases h with header | payload
    · change (Region.mk (encodedArea l).base 24).Contains q at header
      change (Region.mk (encodedArea l).base 1304).Contains q
      exact ⟨header.1,Nat.lt_of_lt_of_le header.2 (Nat.add_le_add_left (by decide : 24 ≤ 1304) _)⟩
    · have ok : Within (Layout.atOffset (encodedArea l) 24 (1 * body.size)) (encodedArea l) :=
        offset_within (encoded_inside v).1 (by change _ ≤ 1304; omega) (by have := admitted.1; omega)
      exact ok.2 q payload
  · apply (items_inside v).2
    change (Region.mk (OnPong.itemsArea l).base 8).Contains q at h
    change (Region.mk (OnPong.itemsArea l).base 40984).Contains q
    exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 8 ≤ 40984) _)⟩

structure DecoderSpace (l : Layout) (pl : Rlp.Baseline.Placement) (auth : Authority) : Prop where
  code : pl.code.Valid
  stack : pl.stack.Valid
  link : pl.callerLink.Valid
  outside : ¬ pl.code.Contains pl.returnAddress
  linkInside : ∀ q, pl.callerLink.Contains q → pl.stack.Contains q
  textData : pl.code.Disjoint l.scratch
  textStack : pl.code.Disjoint pl.stack
  stackData : pl.stack.Disjoint l.scratch
  fetch : ∀ q, pl.code.Contains q → auth.executable q
  stackAccess : ∀ q, pl.stack.Contains q → auth.readable q ∧ auth.writable q
  scratchAccess : ∀ q, l.scratch.Contains q → auth.readable q ∧ auth.writable q

theorem DecoderSpace.valid (h : DecoderSpace l pl auth) (v : l.Valid d)
    (admitted : RLPDecode.Site.admits .message body) :
    pl.valid (decoder l body admitted).call auth := by
  have inp := encoded_inside v
  have out := items_inside v
  refine ⟨h.code,h.stack,h.link,h.outside,h.linkInside,?_,h.fetch,?_,?_⟩
  · change Separated [pl.code,encodedArea l] [pl.stack,OnPong.itemsArea l]
    constructor
    · simp only [List.pairwise_cons,List.mem_singleton,forall_eq]
      exact ⟨out.right h.stackData,by simp⟩
    · intro w hw r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw hr
      rcases hw with rfl | rfl <;> rcases hr with rfl | rfl
      · exact disjoint_flip h.textStack
      · exact inp.right h.stackData
      · exact disjoint_flip (out.right h.textData)
      · exact disjoint_flip (decoder_separate v)
  · intro q read
    rcases read with a | b | c
    · exact (h.scratchAccess q (decoder_readable v admitted (.inl a))).1
    · exact (h.scratchAccess q (decoder_readable v admitted (.inr b))).1
    · exact (h.stackAccess q c).1
  · rintro q (stack | ⟨r,hr,hq⟩)
    · exact h.stackAccess q stack
    · change r ∈ [OnPong.itemsArea l] at hr
      rw [List.mem_singleton] at hr
      exact h.scratchAccess q (out.2 q (hr ▸ hq))

end Discv5.HandleMessage
