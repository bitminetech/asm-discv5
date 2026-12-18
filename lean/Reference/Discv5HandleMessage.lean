import EthLib.Networking.Discv5.Message

namespace Discv5.HandleMessage
open EthLib.Networking.Discv5 (Message MAX_REQUEST_ID_SIZE)
open EthLib.Serialization.Rlp (Item decode)

inductive Handler where
  | ping | pong | findNode | nodes | talkReq
  deriving DecidableEq

def handler (tag : UInt8) : Option Handler :=
  match tag.toNat with
  | 1 => some .ping
  | 2 => some .pong
  | 3 => some .findNode
  | 4 => some .nodes
  | 5 => some .talkReq
  | _ => none

/-- The dispatcher checks the common envelope. Further fields are
    inspected by the individual handlers. Even an unsupported type
    copies a well-formed request ID to the private context. -/
inductive Decision where
  | short
  | malformed
  | nonList
  | missing
  | nested
  | oversized
  | identified (id : ByteArray) (rest : List Item) (target : Option Handler)

def classify (tag : UInt8) : Item → Decision
  | .bytes _ => .nonList
  | .list [] => .missing
  | .list (.list _ :: _) => .nested
  | .list (.bytes id :: rest) =>
    if id.size ≤ MAX_REQUEST_ID_SIZE then .identified id rest (handler tag) else .oversized

def inspect (tag : UInt8) (body : ByteArray) : Decision :=
  match decode body with
  | .error _ => .malformed
  | .ok item => classify tag item

def reference (plaintext : List UInt8) : Decision :=
  match plaintext with
  | [] | [_] => .short
  | tag :: b :: rest => inspect tag ⟨(b :: rest).toArray⟩

def Decision.requestId : Decision → Option ByteArray
  | .identified id _ _ => some id
  | _ => none

def Decision.dispatch : Decision → Option Handler
  | .identified _ _ target => target
  | _ => none

def target : Message → Option Handler
  | .ping .. => some .ping
  | .pong .. => some .pong
  | .findnode .. => some .findNode
  | .nodes .. => some .nodes
  | .talkreq .. => some .talkReq
  | _ => none

end Discv5.HandleMessage
