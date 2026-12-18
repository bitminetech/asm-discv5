import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.OnMessagePacket

open PacketEncode (SameBytes)
open SendMessage (Layout)
open Arm64 (Memory)

def OpenKeep (l : Layout) (m n : Memory) :=
  ∀ q, Retained l q → ¬l.plaintext.Contains q → n.read8 q = m.read8 q

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input} {k : Nat}

theorem OpenKeep.areas (keep : OpenKeep l m n) (v : l.Valid d) (hit : session i = some k) :
    SameBytes m n l.stateArea ∧ SameBytes m n l.actions ∧ SameBytes m n (saves l) := by
  have dest := (decrypt_regions v hit).destination
  exact ⟨⟨v.state.1,fun q h => keep q (.inl (.inr (.inr h)))
      (fun text => v.stateScratch q ⟨h,dest.2 _ text⟩)⟩,
    ⟨v.actions.1,fun q h => keep q (.inl (.inr (.inl h)))
      (fun text => v.scratchActions q ⟨dest.2 _ text,h⟩)⟩,
    ⟨(saves_inside v).1,fun q h => keep q (.inr h)
      (fun text => saves_private v h (.inl (dest.2 _ text)))⟩⟩

theorem incoming_transfer {plain : ByteArray}
    (input : HandleMessage.Incoming l m plain 24)
    (same : SameBytes m n l.plaintext) : HandleMessage.Incoming l n plain 24 := by
  obtain ⟨⟨⟨⟨loc,align,size,cap⟩,start,step,room,off,count⟩,bytes⟩⟩ := input
  have len : l.plaintext.bytes = 1304 := rfl
  refine ⟨⟨⟨⟨loc,align,size,cap.1,?_⟩,start,step,room,⟨off.1,?_⟩,⟨count.1,?_⟩⟩,?_⟩⟩
  · intro j; exact (same.octet _ (by have := j.isLt; omega)).trans (cap.2 j)
  · intro j; exact (same.octet _ (by have := j.isLt; omega)).trans (off.2 j)
  · intro j; exact (same.octet _ (by have := j.isLt; omega)).trans (count.2 j)
  · intro j; exact (same.octet _ (by have := j.isLt; omega)).trans (bytes j)

theorem Outcome.transfer {status : Word} (result : Outcome l i k status m)
    (same : SameBytes m n l.plaintext) : Outcome l i k status n :=
  ⟨result.status_eq,fun ok => ⟨(result.accepted ok).1,
    incoming_transfer (result.accepted ok).2 same⟩,result.failure⟩

end Discv5.OnMessagePacket
