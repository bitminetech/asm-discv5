import ImportedProofs.Discv5SendMessage.Footprint

namespace Discv5.SendMessage
open Arm64 (Memory)
open PacketEncode (Bytes)

variable {l : Layout} {i k : Input} {r s t u : Memory}

/-- The caller receives a nonce pointer. The shell may receive only an
    accounted SEND on completion of the enclosing step. The session table,
    DRBG, saved stack, unused space and other scratch remain private. -/
structure Released (l : Layout) (i : Input) (m : Memory) : Prop where
  nonce : Bytes m l.nonce.base (reference i).nonce.toList
  record : ∀ send, (reference i).send = some send → Published m l i send
  none : (reference i).send = none ↔ ¬Offered i

theorem release (out : Functional l i r t) : Released l i t := by
  refine ⟨out.nonce,?_,?_,absent⟩
  · intro send issued
    have result := out.actions
    unfold QueueResult at result
    rw [issued] at result
    exact result.1
  · intro empty room
    rw [offer room] at empty
    cases empty

structure Disclosure (l : Layout) (i k : Input) (t u : Memory) : Prop where
  left : Released l i t
  right : Released l k u
  publish : (reference i).send = none ↔ (reference k).send = none
  reserved : required i = required k
  sameNonce : (reference i).nonce = (reference k).nonce →
    ∀ j < 12, t.read8 (l.nonce.base + BitVec.ofNat 64 j) = u.read8 (l.nonce.base + BitVec.ofNat 64 j)
  sameAction : ∀ send, (reference i).send = some send → (reference k).send = some send →
    Published t l i send ∧ Published u l i send

theorem disclose (same : PublicChoice i k) (a : Functional l i r t) (b : Functional l k s u) :
    Disclosure l i k t u := by
  have first := release a
  have second := release b
  refine ⟨first,second,first.none.trans ((not_congr (choices_offer same)).trans second.none.symm),
    ?_,?_,fun send x y => ⟨first.record send x,?_⟩⟩
  · unfold required
    rw [same.size]
  · intro h j bound
    have data := first.nonce
    rw [h] at data
    exact (data j (by simpa using bound)).trans (second.nonce j (by simpa using bound)).symm
  · have other := second.record send y
    unfold Published queueRecord at other ⊢
    rw [same.used]
    exact other

end Discv5.SendMessage
