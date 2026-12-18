import ImportedProofs.Discv5OnMessagePacket.Renew
import ImportedProofs.Discv5OnMessagePacket.Routing

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout workPrefix)
open PacketEncode (SameBytes)
open HandleMessage (Directory Incoming Handler childLayout)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {j : Nat} {b : Directory}

/-- Directory invariants concern the request and node tables and the
    sender fields. They are independent of the session timestamp, private
    stack contents and the scratch space used to decrypt the payload. -/
def DirectoryAt (l : Layout) (d : SendMessage.Input) (b : Directory)
    (m : Memory) (i : Input) : Prop :=
  ∀ j, session i = some j → authenticated i j →
    ∀ n : Memory, SameBytes m n (workPrefix l) →
      (∀ q, l.stateArea.Contains q → ¬(l.stampField j).Contains q → n.read8 q = m.read8 q) →
      ∀ id xs h, HandleMessage.reference (plaintext i j).data.toList = .identified id xs (some h) →
        ∀ sp, DirectoryData (childLayout l sp) (refreshed d j) b n id xs h

structure Arrival (l : Layout) (i : Input) (d : SendMessage.Input)
    (j : Nat) (m n : Memory) : Prop where
  hit : session i = some j
  auth : authenticated i j
  input : Incoming l n (plaintext i j) 24
  before : Reply.Before n l (refreshed d j)
  stamp : n.read64 ((l.slot j).base+64) = i.now+1
  other : ∀ q, l.stateArea.Contains q → ¬(l.stampField j).Contains q → n.read8 q = m.read8 q
  work : SameBytes m n (workPrefix l)
  queue : SameBytes m n l.actions

theorem arrival (v : l.Valid d) (reply : l.origin = .reply) (clock : d.now = i.now)
    (start : Reply.Before m l d) (stable : Reply.Stable l m n)
    (hit : session i = some j) (auth : authenticated i j)
    (input : Incoming l n (plaintext i j) 24) (change : Stamped l d j n t) :
    Arrival l i d j m t := by
  have room := v.room
  refine ⟨hit,auth,incoming_transfer input (change.work.inside (decrypt_regions v hit).destination),
    change.ready v (session_bound hit) reply (stable.before v start),?_,
    fun q h a => (change.other q h a).trans (stable.state.byte q h),?_,
    stable.actions.trans change.queue⟩
  · rw [change.stamp,clock]
  · exact stable.work.trans (change.work.slice (off := 0) (len := 208) (by omega))

theorem Arrival.advance (x : Arrival l i d j m n) (v : l.Valid d)
    (same : Intact l n t) : Arrival l i d j m t := by
  have held := same.stable v
  have field := (SendMessage.Layout.field_state v (session_bound x.hit)).1
  refine ⟨x.hit,x.auth,incoming_transfer x.input
      ((same.scratch v).inside (decrypt_regions v x.hit).destination),
    held.before (refreshed_valid v j) x.before,?_,
    fun q h a => (held.state.byte q h).trans (x.other q h a),
    x.work.trans held.work,x.queue.trans held.actions⟩
  exact ((held.state.inside field).first (Nat.le_refl 8)).trans x.stamp

theorem Arrival.handler (x : Arrival l i d j m n) (dir : DirectoryAt l d b m i)
    (child : Handler → Word) :
    HandlerState l (refreshed d j) b n
      (HandleMessage.reference (plaintext i j).data.toList) child :=
  ⟨x.before,fun id xs h eq => dir j x.hit x.auth n x.work x.other id xs h eq (child h)⟩

theorem stable_trans (first : Reply.Stable l m n) (second : Reply.Stable l n t) :
    Reply.Stable l m t :=
  ⟨first.state.trans second.state,first.work.trans second.work,first.actions.trans second.actions⟩

end Discv5.OnMessagePacket
