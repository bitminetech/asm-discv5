import ImportedProofs.Discv5OnHandshake.Handoff
import ImportedProofs.Discv5OnMessagePacket.Stable

namespace Discv5.OnHandshake
open SendMessage (Layout)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact OpenKeep saves saves_inside saves_private incoming_transfer)
open Arm64 (Memory)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {d : SendMessage.Input} {m n : Memory}
  {i : Input} {k : SessionKeys} {off : Nat}

theorem CipherInput.transfer (start : CipherInput l i off m) (decoded : Decoded i)
    (header : SameBytes m n (decodedHeader l)) (source : SameBytes m n (inbound l))
    (capacity : n.read64 l.plaintext.base = m.read64 l.plaintext.base) : CipherInput l i off n := by
  have aad := header.slice (off := 528) (len := 536) (by change 528 + 536 ≤ 1064; decide)
  refine ⟨start.layout,source.list start.layout (Nat.le_refl _) start.packet,
    aad.list decoded.matching.layouts.1 (Nat.le_refl _) start.aad,?_,capacity.trans start.capacity⟩
  intro j
  have nonce := header.slice (off := 16) (len := 12) (by change 16+12 ≤ 1064; decide)
  exact (nonce.octet _ j.isLt).trans (start.nonce j)

theorem CipherInput.advance (start : CipherInput l i off m) (valid : l.Valid d)
    (decoded : Decoded i) (frame : Intact l m n) : CipherInput l i off n :=
  let work := frame.scratch valid
  let parts := decrypt_regions valid
  start.transfer decoded (work.inside parts.head) (work.inside parts.source)
    ((work.inside parts.destination).first (by change 8 ≤ 1304; decide))

theorem Encrypted.advance (start : Encrypted l i off k m) (valid : l.Valid d)
    (decoded : Decoded i) (frame : Intact l m n) : Encrypted l i off k n :=
  ⟨start.toCipherInput.advance valid decoded frame,
    fun j => (((frame.scratch valid).inside (decrypt_regions valid).key).octet _ j.isLt).trans
      (start.key j)⟩

theorem open_areas (keep : OpenKeep l m n) (v : l.Valid d) :
    SameBytes m n l.stateArea ∧ SameBytes m n l.actions ∧ SameBytes m n (saves l) := by
  have dest := (decrypt_regions v).destination
  exact ⟨⟨v.state.1,fun q h => keep q (.inl (.inr (.inr h)))
      (fun text => v.stateScratch q ⟨h,dest.2 _ text⟩)⟩,
    ⟨v.actions.1,fun q h => keep q (.inl (.inr (.inl h)))
      (fun text => v.scratchActions q ⟨dest.2 _ text,h⟩)⟩,
    ⟨(saves_inside v).1,fun q h => keep q (.inr h)
      (fun text => saves_private v h (.inl (dest.2 _ text)))⟩⟩

theorem Outcome.transfer {status : Word} (result : Outcome l i k status m)
    (same : SameBytes m n l.plaintext) : Outcome l i k status n :=
  ⟨result.status_eq,fun ok => ⟨(result.accepted ok).1,
    incoming_transfer (result.accepted ok).2 same⟩,result.failure⟩

end Discv5.OnHandshake
