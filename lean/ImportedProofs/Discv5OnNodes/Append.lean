import Proofs.Discv5NodesRecordAction
import ImportedProofs.Discv5OnNodes.Preserve

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open Arm64 (Memory)
open Crypto.Baseline (Address)
open PacketEncode (SameBytes)
open SendMessage (offset_within offset_nat)
open SendMessage.Layout (atOffset)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {a : Address} {u v w : Nat} {x : EmitFound.Record}

def nextUsed (u : Nat) (action : Option EmitFound.Record) :=
  (action.map fun r => r.reservation.usedAfter).getD u

/-- Existing payloads and both immutable header words stay in place even
    when several consecutive records cause successful FOUND reservations. -/
structure Appended (l : Layout) (u v : Nat) (m n : Memory) : Prop where
  endAt : QueueAt l n v
  growth : u ≤ v
  earlier : ∀ a, l.actions.Contains a → a.toNat < l.actions.base.toNat + (24+u) →
    ¬(atOffset l.actions 16 8).Contains a → n.read8 a = m.read8 a

theorem Appended.trans (p : Appended l u v m n) (q : Appended l v w n t) : Appended l u w m t := by
  refine ⟨q.endAt,Nat.le_trans p.growth q.growth,?_⟩
  intro a inside lt away
  have := p.growth
  exact (q.earlier a inside (by omega) away).trans (p.earlier a inside lt away)

theorem QueueAt.same (q : QueueAt l m u) (same : SameBytes m n l.actions) : Appended l u u m n := by
  have := q.room
  exact ⟨⟨(same.first (by omega)).trans q.cap,(same.word 8 (by omega)).trans q.offset,
    (same.word 16 (by omega)).trans q.used,q.room,q.aligned⟩,le_rfl,fun a hit _ _ => same.2 a hit⟩

theorem emitted_size {e : EthLib.Networking.Enr.Enr} {id : Nat → BitVec 8}
    (q : QueueAt l m u)
    (ok : EmitFound.reference l.actions.bytes u id e = some x) :
    0 < x.reservation.length ∧ x.reservation.offset = 24 + u ∧
    x.reservation.usedAfter = u + x.reservation.length ∧
    24 + x.reservation.usedAfter ≤ l.actions.bytes ∧ x.reservation.usedAfter % 8 = 0 := by
  cases encoded : e.encode with
  | error => simp [EmitFound.reference,encoded] at ok
  | ok wire =>
    rw [EmitFound.reference_encoded _ _ _ encoded,Action.reference] at ok
    split at ok
    · rename_i room
      cases ok
      have fits := q.room
      have align := q.aligned
      simp only [EmitFound.length,EmitFound.dataOffset,Action.bufferHeader] at room ⊢
      refine ⟨by omega,True.intro,True.intro,by omega,by omega⟩
    · contradiction

def Earlier (l : Layout) (u : Nat) (m n : Memory) :=
  ∀ a, l.actions.Contains a → a.toNat < l.actions.base.toNat + (24+u) →
    ¬(atOffset l.actions 16 8).Contains a → n.read8 a = m.read8 a

theorem prefix_away (valid : l.actions.Valid) (fit : 24+u < l.actions.bytes)
    (k : Nat) (lt : a.toNat < l.actions.base.toNat + (24+u)) :
    ¬(⟨l.actions.base + num (24+u),k⟩ : Discv5.Baseline.Region).Contains a := by
  intro bad
  have first : (atOffset l.actions (24+u) 1).base.toNat ≤ a.toNat := bad.1
  rw [offset_nat valid (by omega) (by decide)] at first
  omega

theorem appended_of_emitted {e : EthLib.Networking.Enr.Enr} {id : Nat → BitVec 8}
    (valid : l.actions.Valid) (q : QueueAt l m u)
    (ok : EmitFound.reference l.actions.bytes u id e = some x)
    (earlier : Earlier l u m n)
    (used : n.read64 (l.actions.base+16) = num x.reservation.usedAfter) :
    Appended l u x.reservation.usedAfter m n := by
  obtain ⟨pos,_,delta,fit,aligned⟩ := emitted_size q ok
  have room := q.room
  have head := offset_within (off := 0) (n := 16) valid (by omega) (by decide)
  have fixed : SameBytes m n (atOffset l.actions 0 16) := by
    refine ⟨head.1,?_⟩
    intro a hit
    have sep : (atOffset l.actions 0 16).Disjoint (atOffset l.actions 16 8) :=
      SendMessage.offsets_apart valid (by decide) (by omega) (by decide) (by decide)
    apply earlier a (head.2 a hit) _ (fun bad => sep a ⟨hit,bad⟩)
    have hi := hit.2
    change a.toNat < (l.actions.base + 0#64).toNat + 16 at hi
    rw [BitVec.add_zero] at hi
    omega
  have h : SameBytes m n (⟨l.actions.base,16⟩ : Crypto.Baseline.Region) := by
    simpa [atOffset] using fixed
  exact ⟨⟨(h.first (by change 8 ≤ 16; decide)).trans q.cap,(h.word 8 (by change 8+8 ≤ 16; decide)).trans q.offset,used,fit,aligned⟩,
    by omega,earlier⟩

end Discv5.OnNodes
