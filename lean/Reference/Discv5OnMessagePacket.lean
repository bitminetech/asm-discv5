import ImportedProofs.Discv5MessageDecrypt.Reference
import ImportedProofs.Discv5SendWhoareyouReference
import ImportedProofs.Discv5ChallengeNewReference
import Reference.Discv5HandleMessage
import Reference.Discv5SessionFind
import Reference.Discv5ChallengeFind

namespace Discv5.OnMessagePacket

open Crypto.Reference (AES128Key ByteList)
open SendWhoareyou (Challenge)
open EthLibPacket.Networking.Discv5 (NodeId)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

structure Input where
  packet : ByteArray
  header : MessageDecrypt.Header
  sender : NodeId
  endpoint : Discv5.SendPacket.Destination
  padding : Fin 32 → UInt8
  now : Word
  sessions : Nat → SessionFind.Slot
  readKey : Nat → AES128Key
  slots : Nat → ChallengeFind.Slot
  pending : Nat → Challenge
  nodes : Nat → NodeFind.Slot
  sequence : Nat → Word
  randomKey : Random.Reference.Key
  counter : Word
  capacity : Nat
  used : Nat

def extend (f : Fin 32 → Byte) (n : Nat) : Byte :=
  if h : n < 32 then f ⟨n,h⟩ else 0

def Input.peer (i : Input) (k : Fin 32) : Byte := (i.sender.get k).toBitVec

def Input.address (i : Input) := SendPacket.endpointBytes i.endpoint i.padding

def session (i : Input) :=
  SessionFind.reference i.sessions (extend i.peer) (extend i.address)

def attempt (i : Input) (j : Nat) :=
  MessageDecrypt.openMessage i.packet i.header (i.readKey j) 1304

def mint (i : Input) : ChallengeNew.Input :=
  ⟨i.peer,i.address,i.now,i.header.nonce,i.nodes,i.sequence,i.randomKey,i.counter⟩

def fresh (i : Input) : Challenge :=
  ⟨i.sender,i.endpoint,i.padding,ChallengeNew.draw16 i.randomKey i.counter,
    i.header.nonce,ChallengeNew.draw16 i.randomKey (i.counter + 1),
    UInt64.ofNat (ChallengeNew.knownSequence (mint i)).toNat⟩

def probe (i : Input) : ChallengeFind.Result :=
  ChallengeFind.reference i.slots (extend i.peer) (extend i.address) i.now 0

def afterProbe (i : Input) (j : Nat) : ChallengeFind.Slot :=
  if j ∈ (probe i).cleared then { i.slots j with sent := 0 } else i.slots j

def allocate (i : Input) : ChallengeFind.Result :=
  ChallengeFind.reference (afterProbe i) (extend i.peer) (extend i.address) i.now 1

inductive Decision where
  | authenticated (j : Nat) (plaintext : ByteArray)
  | reuse (j : Nat)
  | create (j : Nat)

/-- The second search ranks free slots first and is proved to find a slot.
    The first search may have already cleared expired timestamps. -/
def challenge (i : Input) : Decision :=
  match (probe i).selected with
  | some j => .reuse j
  | none => .create ((allocate i).selected.getD 0)

def reference (i : Input) : Decision :=
  match session i with
  | none => challenge i
  | some j =>
    match (attempt i j).2 with
    | some clear => .authenticated j clear.bytes
    | none => challenge i

inductive Effect where
  | refresh (index : Nat) (timestamp : Word)
  | dispatch (decision : HandleMessage.Decision)
  | expire (index : Nat)
  | issue (index : Nat) (record : ChallengeNew.Output)
  | respond (index : Nat) (action : Option SendPacket.Send)

def effects (i : Input) : Decision → List Effect
  | .authenticated j plaintext =>
      [.refresh j (i.now + 1),.dispatch (HandleMessage.reference plaintext.data.toList)]
  | .reuse j =>
      (probe i).cleared.map Effect.expire ++
      [.respond j (SendWhoareyou.reference i.capacity i.used (i.pending j))]
  | .create j =>
      ((probe i).cleared ++ (allocate i).cleared).map Effect.expire ++
      [.issue j (ChallengeNew.reference (mint i)),.respond j (SendWhoareyou.reference i.capacity i.used (fresh i))]

end Discv5.OnMessagePacket
