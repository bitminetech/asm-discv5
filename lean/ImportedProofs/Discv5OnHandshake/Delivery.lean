import ImportedProofs.Discv5OnHandshake.ReplyInstall

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout Within offset_within offsets_apart tableSlot SameSlot workPrefix work_field)
open SendMessage.Layout (atOffset slot_inside session_inside slot_fields)
open PacketEncode (SameBytes Bytes)
open OnMessagePacket (sessions_apart ScanFrame Intact incoming_transfer)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n t : Memory}
  {k : SessionKeys} {j : Nat}

/-- The responder dispatches only the authenticated plaintext. The session
    is already installed when the handler makes its first reply. -/
structure Delivery (l : Layout) (d : SendMessage.Input) (i : Input) (k : SessionKeys)
    (m : Memory) : Prop where
  auth : authenticated i k
  input : HandleMessage.Incoming l m (plaintext i k) 24
  ready : Reply.Before m l (updated d i k)

theorem Installed.delivery {code : Word} (v : l.Valid d) (reply : l.origin = .reply)
    (h : Installed l i k m n) (prior : Reply.Before m l d)
    (opened : Outcome l i k code m) (success : code = 0) : Delivery l d i k n := by
  have auth : authenticated i k := by
    by_contra bad
    have eq := success.symm.trans (opened.failure bad)
    contradiction
  exact ⟨auth,incoming_transfer (opened.accepted auth).2
    ((h.workspace v).inside (decrypt_regions v).destination),h.ready v reply prior⟩

theorem Delivery.advance (a : Delivery l d i k m) (v : l.Valid d) (reply : l.origin = .reply)
    (same : ReplyKeep l m n) (w : SameBytes m n l.scratch) : Delivery l d i k n :=
  ⟨a.auth,incoming_transfer a.input (w.inside (decrypt_regions v).destination),
    same.before (updated_valid v i k) reply a.ready⟩

theorem Delivery.scan (a : Delivery l d i k m) (v : l.Valid d) (reply : l.origin = .reply)
    (h : ScanFrame l m n) : Delivery l d i k n :=
  a.advance v reply (ReplyKeep.scan v h) (h.scratch v)

theorem Delivery.add (a : Delivery l d i k m) (v : l.Valid d) (reply : l.origin = .reply)
    (h : AddFrame l m n) : Delivery l d i k n :=
  a.advance v reply (ReplyKeep.add v h) (h.workspace v)

def DirectoryAt (l : Layout) (d : SendMessage.Input) (i : Input) (k : SessionKeys)
    (m : Memory) (b : HandleMessage.Directory) :=
  ∀ id xs h, HandleMessage.reference (plaintext i k).data.toList = .identified id xs (some h) →
    ∀ sp, OnMessagePacket.DirectoryData (HandleMessage.childLayout l sp) (updated d i k) b m id xs h

theorem Delivery.handler {b : HandleMessage.Directory} (a : Delivery l d i k m)
    (dir : DirectoryAt l d i k m b) (child : HandleMessage.Handler → Word) :
    OnMessagePacket.HandlerState l (updated d i k) b m
      (HandleMessage.reference (plaintext i k).data.toList) child :=
  ⟨a.ready,fun id xs h eq => dir id xs h eq (child h)⟩

end Discv5.OnHandshake
