import ImportedProofs.Discv5HandleMessage.Retained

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

open PacketEncode (SameBytes)
open Crypto.Baseline (Address Region)
open SendMessage (Within offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
variable {n : Memory} {d : SendMessage.Input} {q : Address} {code : Address → Prop}

def headerArea (l : Layout) : Region := ⟨l.scratch.base,64⟩
def senderArea (l : Layout) := atOffset l.scratch 176 32
def idArea (l : Layout) := atOffset l.scratch 64 16

/-- The dispatcher may change the ID, input copy and output records.
    Other routing and reply inputs remain available to the selected child. -/
def ProtectedByte (l : Layout) (q : Word) :=
  l.stateArea.Contains q ∨ l.actions.Contains q ∨
    (headerArea l).Contains q ∨ (senderArea l).Contains q

theorem header_inside (v : l.Valid d) : Within (headerArea l) l.scratch := by
  have atZero := offset_within v.scratch.1 (off := 0) (n := 64) (by have := v.room; omega) (by decide)
  simpa [headerArea,atOffset] using atZero

theorem sender_inside (v : l.Valid d) : Within (senderArea l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem id_inside (v : l.Valid d) : Within (idArea l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem ProtectedByte.area (h : ProtectedByte l q) (v : l.Valid d) :
    Reply.footprint l code q := by
  rcases h with state | queue | header | sender
  · exact .inr (.inr (.inr (.inl state)))
  · exact .inr (.inr (.inr (.inr (.inr queue))))
  · exact .inr (.inr (.inr (.inr (.inl ((header_inside v).2 q header)))))
  · exact .inr (.inr (.inr (.inr (.inl ((sender_inside v).2 q sender)))))

theorem retained_of_bytes (v : l.Valid d)
    (eq : ∀ a, ProtectedByte l a → n.read8 a = m.read8 a) : Retained l m n :=
  ⟨⟨v.state.1,fun z h => eq z (.inl h)⟩,⟨v.actions.1,fun z h => eq z (.inr (.inl h))⟩,
    ⟨(header_inside v).1,fun z h => eq z (.inr (.inr (.inl h)))⟩,
    ⟨(sender_inside v).1,fun z h => eq z (.inr (.inr (.inr h)))⟩⟩

theorem Retained.byte (h : Retained l m n) (hit : ProtectedByte l q) : n.read8 q = m.read8 q := by
  rcases hit with a | b | c | e
  · exact h.state.byte q a
  · exact h.actions.byte q b
  · exact h.header.byte q c
  · exact h.sender.byte q e

theorem ProtectedByte.apart {off len : Nat} (h : ProtectedByte l q) (v : l.Valid d)
    (low : 64 ≤ off) (pos : 0 < len) (room : off+len ≤ l.scratch.bytes)
    (away : off+len ≤ 176 ∨ 208 ≤ off) :
    ¬(atOffset l.scratch off len).Contains q := by
  intro hit
  have work := (offset_within v.scratch.1 room pos).2 q hit
  rcases h with a | b | c | e
  · exact v.stateScratch q ⟨a,work⟩
  · exact v.scratchActions q ⟨work,b⟩
  · have sep := offsets_apart v.scratch.1 (show 0+64 ≤ off by omega) room (by decide) pos
    have zero : atOffset l.scratch 0 64 = headerArea l := by simp [atOffset,headerArea]
    rw [zero] at sep
    exact sep q ⟨c,hit⟩
  · rcases away with left | right
    · exact offsets_apart v.scratch.1 left (show 176+32 ≤ l.scratch.bytes by have := v.room; omega)
        pos (by decide) q ⟨hit,e⟩
    · exact offsets_apart v.scratch.1 (show 176+32 ≤ off from right) room (by decide) pos q ⟨e,hit⟩

theorem ProtectedByte.safe (h : ProtectedByte l q) (v : l.Valid d) :
    ¬(idArea l).Contains q ∧ ¬(encodedArea l).Contains q ∧ ¬(OnPong.itemsArea l).Contains q :=
  ⟨h.apart v (by decide) (by decide) (by have := v.room; omega) (by decide),
   h.apart v (by decide) (by decide) (by have := v.room; omega) (by decide),
   h.apart v (by decide) (by decide) (by have := v.room; omega) (by decide)⟩

theorem copy_retains {dst src : Word} {len : Nat} (v : l.Valid d)
    (path : RequestDispatch.Copied l code dst src len m n)
    (area : Within ⟨dst,len⟩ (idArea l) ∨ Within ⟨dst,len⟩ (encodedArea l)) :
    Retained l m n := by
  apply retained_of_bytes v
  intro a hit
  apply path.stable a (hit.area v)
  intro put
  rcases area with id | enc
  · exact (hit.safe v).1 (id.2 a put)
  · exact (hit.safe v).2.1 (enc.2 a put)

end Discv5.HandleMessage
