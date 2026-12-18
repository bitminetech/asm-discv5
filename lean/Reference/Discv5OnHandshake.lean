import Reference.Discv5ChallengeFind
import Reference.Discv5OnAddNode
import Reference.Discv5SessionPut
import Reference.Discv5IDVerify
import Reference.Discv5DeriveKeys
import Reference.Discv5HandleMessage
import ImportedProofs.Discv5ENRDecode.Reference
import ImportedProofs.Discv5MessageDecrypt.Reference

namespace Discv5.OnHandshake

open EthLibIdentity.Networking.Discv5 (NodeId SessionKeys)
open Crypto.Reference (AES128Key)

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

structure Input where
  packet : ByteArray
  header : MessageDecrypt.Header
  decoded : Vector UInt8 1064
  record : ByteArray
  sender : NodeId
  recipient : NodeId
  endpoint : Vector UInt8 32
  privateKey : Vector UInt8 32
  now : Word
  challenges : Nat → ChallengeFind.Slot
  challenge : Nat → Vector UInt8 63
  table : NodeAdd.Table
  peerKey : Nat → Vector UInt8 33
  sessions : Nat → SessionFind.Slot

def bytes (v : Vector UInt8 n) (k : Nat) : Byte :=
  if h : k < n then v[k].toBitVec else 0

def probe (i : Input) :=
  ChallengeFind.reference i.challenges (bytes i.sender) (bytes i.endpoint) i.now 0

def lookup (i : Input) :=
  NodeFind.reference (fun j => (i.table.slots j).findView) (bytes i.sender)

inductive Source where
  | cached (slot : Nat)
  | supplied (record : NodeAdd.CheckedRecord)

def Source.key (i : Input) : Source → Vector UInt8 33
  | .cached k => i.peerKey k
  | .supplied r => r.publicKey

/-- A supplied record is authoritative. Neither decoding failure nor an
    identity mismatch falls back to an existing entry in the peer table. -/
def resolve (i : Input) : Option Source :=
  if i.record.size = 0 then (lookup i).map Source.cached
  else
    match ENRDecode.reference 10240 i.record with
    | .checked r =>
      if r.nodeId = i.sender then
        if h : r.publicKey.size = 33 then some (.supplied (OnAddNode.routed i.record r h))
        else none
      else none
    | _ => none

def identity (i : Input) (j : Nat) (source : Source) : IDVerify.Input :=
  ⟨source.key i, i.challenge j, i.decoded, i.recipient⟩

def ephemeral (i : Input) : Vector UInt8 33 :=
  Vector.ofFn fun k => i.decoded[160 + k.val]'(by omega)

def derivation (i : Input) (j : Nat) : DeriveKeys.Input :=
  ⟨i.privateKey, ephemeral i, i.challenge j, i.sender, i.recipient⟩

def readKey (keys : SessionKeys) : AES128Key :=
  Vector.ofFn fun k => keys.initiatorKey[k.val]!

def attempt (i : Input) (keys : SessionKeys) :=
  MessageDecrypt.openMessage i.packet i.header (readKey keys) 1304

inductive Decision where
  | missing
  | unknown (j : Nat)
  | unverified (j : Nat) (source : Source)
  | invalidKey (j : Nat) (source : Source)
  | rejected (j : Nat) (source : Source) (keys : SessionKeys)
  | accepted (j : Nat) (source : Source) (keys : SessionKeys) (clear : ByteArray)

def afterKdf (i : Input) (j : Nat) (source : Source) : Option SessionKeys → Decision
  | none => .invalidKey j source
  | some keys =>
    match (attempt i keys).2 with
    | none => .rejected j source keys
    | some plain => .accepted j source keys plain.bytes

def verify (i : Input) (j : Nat) (source : Source) : Decision :=
  match IDVerify.reference (identity i j source) with
  | .checked true => afterKdf i j source (DeriveKeys.reference (derivation i j))
  | _ => .unverified j source

def reference (i : Input) : Decision :=
  match (probe i).selected with
  | none => .missing
  | some j =>
    match resolve i with
    | none => .unknown j
    | some s => verify i j s

def selected (i : Input) := SessionPut.selected i.sessions (bytes i.sender) (bytes i.endpoint)

/-- At the responder the second half is the write key and the first is the read key. -/
def payload (i : Input) (keys : SessionKeys) :=
  SessionPut.inserted (bytes i.sender) (bytes i.endpoint)
    (fun k => keys.recipientKey[k]!.toBitVec) (fun k => keys.initiatorKey[k]!.toBitVec) i.now

inductive Effect where
  | expire (slot : Nat)
  | install (slot : Nat) (value : SessionPut.Payload)
  | consume (slot : Nat)
  | route (record : NodeAdd.CheckedRecord) (result : NodeAdd.Decision)
  | dispatch (decision : HandleMessage.Decision)

def routing (i : Input) : Source → List Effect
  | .cached _ => []
  | .supplied r => [.route r (NodeAdd.reference i.table r)]

def commit (i : Input) : Decision → List Effect
  | .accepted j s keys clear =>
    [.install (selected i) (payload i keys), .consume j] ++ routing i s ++
      [.dispatch (HandleMessage.reference clear.data.toList)]
  | _ => []

/-- Expired slots in the searched prefix are cleared even on rejection. -/
def effects (i : Input) : List Effect :=
  (probe i).cleared.map Effect.expire ++ commit i (reference i)

end Discv5.OnHandshake
