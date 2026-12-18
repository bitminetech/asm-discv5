import ImportedProofs.Discv5OnMessagePacket.Survey

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout Within)
open PacketEncode (SameBytes)
open SendWhoareyou (Challenge)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {j : Nat} {issue : Bool} {c : Challenge}

structure PendingReply (l : Layout) (i : Input) (j : Nat) (issue : Bool)
    (c : Challenge) (m n : Memory) : Prop where
  state : ChallengeState l i j issue c m n
  queue : QueueData l i n
  unchanged : SameBytes m n l.actions

theorem Survey.pending (x : Survey l i m n) (v : l.Valid d) (pending : Pending l i m)
    (hit : (probe i).selected = some j) : PendingReply l i j false (i.pending j) m n :=
  ⟨x.reuse v pending hit,x.queue,x.frame.actions v⟩

theorem Survey.created (x : Survey l i m n) (v : l.Valid d) (hj : j < 32)
    (written : Recorded t.read8 (challengeSlot l j).base (fresh i))
    (stamp : t.read64 ((challengeSlot l j).base + 64) = i.now + 1)
    (counter : t.read64 (l.state + 144) = i.counter+2)
    (keep : MintKeep l j n t) : PendingReply l i j true (fresh i) m t := by
  obtain ⟨work,queue,_⟩ := keep.areas v hj
  exact ⟨x.issued v hj written stamp counter keep,x.queue.preserved v work queue,
    (x.frame.actions v).trans queue⟩

theorem PendingReply.advance (x : PendingReply l i j issue c m n) (v : l.Valid d)
    (same : Intact l n t) : PendingReply l i j issue c m t :=
  ⟨x.state.advance v (same.state v),x.queue.scanned v same.scan,
    x.unchanged.trans (same.actions v)⟩

/-- A short queue suppresses the datagram, but the expiry and challenge
    work has already committed. A posted datagram belongs to the caller. -/
structure Publication (l : Layout) (i : Input) (j : Nat) (issue : Bool)
    (c : Challenge) (m n : Memory) : Prop where
  state : ChallengeState l i j issue c m n
  result : ReplyResult l i c m n
  full : 24 + i.used + 120 ≤ i.capacity → ∃ r, enqueue i c = some r ∧ Posted l i n r ∧
    r.reservation.usedAfter = i.used + 120 ∧ r.packet = c.wireBytes ∧
    Within (replyBody l i) l.actions ∧ Within (replyCount l) l.actions ∧
    (replyCount l).Disjoint (replyBody l i)
  short : i.capacity < 24 + i.used + 120 → enqueue i c = none ∧ SameBytes m n l.actions

theorem PendingReply.publish (x : PendingReply l i j issue c m n) (v : l.Valid d)
    (bounds : QueueBounds l i) (keep : SendKeep l n t) (posted : ReplyResult l i c n t) :
    Publication l i j issue c m t := by
  have result := posted.initial x.unchanged
  refine ⟨x.state.advance v keep.1,result,?_,?_⟩
  · intro room
    have existsSend : ∃ r, enqueue i c = some r := by
      unfold enqueue Action.bufferHeader
      rw [if_pos (by omega)]
      exact ⟨_,rfl⟩
    obtain ⟨r,hit⟩ := existsSend
    have shape := record_shape hit
    unfold ReplyResult at result
    rw [hit] at result
    exact ⟨r,hit,result.1,shape.2.1,shape.2.2.1,reply_fits v bounds hit⟩
  · intro short
    have miss : enqueue i c = none := by
      unfold enqueue Action.bufferHeader
      rw [if_neg (by omega)]
    unfold ReplyResult at result
    rw [miss] at result
    exact ⟨miss,result⟩

theorem Publication.initial (x : Publication l i j issue c n t)
    (state : SameBytes m n l.stateArea) (queue : SameBytes m n l.actions) :
    Publication l i j issue c m t :=
  ⟨x.state.initial state,x.result.initial queue,x.full,
    fun h => ⟨(x.short h).1,queue.trans (x.short h).2⟩⟩

end Discv5.OnMessagePacket
