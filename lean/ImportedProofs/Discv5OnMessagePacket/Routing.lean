import ImportedProofs.Discv5OnMessagePacket.Sender

namespace Discv5.OnMessagePacket
open Arm64 (Memory)
open SendMessage (Layout)
open HandleMessage (Needs Handler Directory pongInput findInput nodesInput Decision childLayout)
open EthLib.Serialization.Rlp (Item)

variable {l : Layout} {d : SendMessage.Input} {m : Memory} {b : Directory}
  {id : ByteArray} {xs : List Item} {h : Handler}

/-- These are facts about the caller's request table, node directory and
    stored record encodings. Invalid tags never require handler data. -/
def DirectoryData (l : Layout) (d : SendMessage.Input) (b : Directory)
    (m : Memory) (id : ByteArray) (xs : List Item) : Handler → Prop
  | .ping | .talkReq => True
  | .pong => OnPong.Routing l (pongInput l m b id xs) d m
  | .findNode =>
    let query := findInput d b id xs
    OnFindNode.Routing l query m ∧
      ∀ x, OnFindNode.Recognized query x →
        (OnFindNode.record l query x).Canonical ∧ NodesSend.Borrow l m (OnFindNode.record l query x)
  | .nodes =>
    let query := nodesInput l m d b id xs
    OnNodes.Routing l query m ∧
      (m.read8 ((RequestDispatch.record l (OnNodes.indexOf query)).base+136)).toNat ≤ 3 ∧
      OnNodes.BoundedRow l query m

theorem handler_needs (reply : l.origin = .reply) (held : Reply.Before m l d)
    (sp : Word) (data : DirectoryData (childLayout l sp) d b m id xs h) :
    Needs (childLayout l sp) m d b id xs h := by
  have ready : Reply.Before m (childLayout l sp) d :=
    ⟨held.udp,⟨held.queue.ptr,held.queue.capacity,held.queue.used,held.queue.endpoint⟩,
      held.state,held.now,held.peer,held.source,⟨held.random.seed,held.random.cursor⟩,
      held.slots,held.counter,held.key,held.size,held.offset⟩
  have mode : (childLayout l sp).origin = .reply := reply
  cases h with
  | ping => exact ⟨ready,sender_source mode ready.queue id⟩
  | talkReq => exact ready
  | pong => exact ⟨RequestDispatch.core_of_before ready,data⟩
  | findNode => exact ⟨ready,data⟩
  | nodes => exact ⟨RequestDispatch.core_of_before ready,data⟩

structure HandlerState (l : Layout) (d : SendMessage.Input) (b : Directory)
    (m : Memory) (outcome : HandleMessage.Decision) (child : Handler → Word) : Prop where
  before : Reply.Before m l d
  directory : ∀ id xs h, outcome = .identified id xs (some h) →
    DirectoryData (childLayout l (child h)) d b m id xs h

end Discv5.OnMessagePacket
