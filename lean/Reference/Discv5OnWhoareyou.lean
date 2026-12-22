import Reference.Discv5RequestFind
import Reference.Discv5SessionPut
import Reference.Discv5DeriveKeys
import Reference.Discv5IDSign
import ImportedProofs.Discv5RequestsResend.Plan

namespace Discv5.OnWhoareyou

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point ofBytesBE)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Layout Word draw)
open Discv5.RequestDispatch (record marker wireAt)
open Discv5.Random.Reference (finalCounter)

/-- The peer and endpoint in the send context are borrowed from the first
matching live request. A miss never uses either field. -/
structure Input where
  mem : Arm64.Memory
  layout : Layout
  send : SendMessage.Input

def read (i : Input) (q : Word) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun k => UInt8.ofBitVec (i.mem.read8 (q + BitVec.ofNat 64 k.val))

def request (i : Input) (j : Nat) := (record i.layout j).base

def slots (i : Input) (j : Nat) : RequestFind.Slot :=
  ⟨marker i.mem i.layout j,fun k => i.mem.read8 (request i j + 112 + BitVec.ofNat 64 k)⟩

def find (i : Input) :=
  RequestFind.reference (slots i) (fun k => i.mem.read8 (i.layout.scratch.base + 152 + BitVec.ofNat 64 k))

def waiting (i : Input) : Option Nat := do
  let j ← find i
  if (slots i j).marker = 1 then some j else none

def sequence (i : Input) := i.mem.read64 (i.layout.state + 104)
def recordSize (i : Input) := (i.mem.read64 (i.layout.state + 184)).toNat
def remoteSequence (i : Input) := i.mem.read64 (i.layout.scratch.base + 224)

structure Input.Valid (i : Input) : Prop where
  core : RequestDispatch.Core i.mem i.layout i.send
  peer : ∀ j, waiting i = some j → RequestDispatch.Node i.mem (request i j) i.send
  record : recordSize i ≤ 300
  message : ∀ j < 32, (wireAt i.mem i.layout j).Valid

def challenge (i : Input) := read i (i.layout.scratch.base + 688) 63

def ephemeral (i : Input) := draw i.send i.send.start 32

def afterKey (i : Input) := finalCounter i.send.start 32
def afterIV (i : Input) := finalCounter (afterKey i) 16
def afterNonce (i : Input) := finalCounter (afterIV i) 8

def publicKey (key : Vector UInt8 32) : Option (Vector UInt8 33) :=
  let k := ofBytesBE key.toList
  if h : 0 < k ∧ k < Fn.modulus then
    let encoded := (Point.mul ⟨k,h.2⟩ Point.generator).encodeCompressed
    some (Vector.ofFn fun j => encoded[j.val]!)
  else none

def derivation (i : Input) (j : Nat) : DeriveKeys.Input :=
  ⟨ephemeral i,read i (request i j + 32) 33,challenge i,i.send.localId,i.send.peer⟩

def signing (i : Input) (pub : Vector UInt8 33) : IDSign.Input :=
  ⟨read i i.layout.state 32,challenge i,pub,i.send.peer⟩

def attached (i : Input) : ByteArray :=
  if (remoteSequence i).toNat < (sequence i).toNat then
    ⟨(read i (i.layout.state + 192) (recordSize i)).toArray⟩
  else .empty

def nonce (i : Input) : Vector UInt8 12 :=
  EthLib.Base.ByteOrder.toBE 4 1 ++ draw i.send (afterIV i) 8

def selected (i : Input) :=
  SessionPut.selected (fun j => (i.send.sessions j).slot) i.send.idByte i.send.endpointByte

/-- The initiator sends with the first half of the key material. The
new session already has sequence one when the packet encoder runs. -/
def installation (i : Input) (keys : SessionKeys) : SessionPut.Payload :=
  let entry := SessionPut.inserted i.send.idByte i.send.endpointByte
    (fun k => keys.initiatorKey[k]!.toBitVec) (fun k => keys.recipientKey[k]!.toBitVec) i.send.now
  {entry with counter := 1}

def writeKey (keys : SessionKeys) : Vector UInt8 16 :=
  Vector.ofFn fun k => keys.initiatorKey[k.val]!

def packet (i : Input) (j : Nat) (pub : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) : PacketEncode.Input where
  iv := draw i.send (afterKey i) 16
  nonce := nonce i
  flag := 2
  source := i.send.localId
  identityNonce := Vector.replicate 16 0
  sequence := 0
  signature := Vector.ofFn fun k => sig[k.val]!
  ephemeralKey := pub
  record := attached i
  destination := i.send.peer
  key := writeKey keys
  message := ((wireAt i.mem i.layout j).packet i.send).plaintext
  capacity := 1304

def resendInput (i : Input) (keys : SessionKeys) (send : Option SendPacket.Send) : SendMessage.Input :=
  let saved := installation i keys
  let slot : SessionFind.Slot := ⟨saved.marker,saved.identifier,saved.endpoint⟩
  let session : SendMessage.Session := ⟨slot,saved.counter,writeKey keys⟩
  {i.send with start := afterNonce i
               sessions := fun k => if k = selected i then session else i.send.sessions k
               used := match send with | none => i.send.used | some act => act.reservation.usedAfter}

inductive Effect where
  | advance (counter : Word)
  | install (index : Nat) (value : SessionPut.Payload)
  | send (action : SendPacket.Send)
  | answered (slot : Nat) (newNonce : Vector UInt8 12) (deadline : Word)
  | resend (sends : List RequestsResend.Emission)

def publish (i : Input) (j : Nat) (keys : SessionKeys) (out : PacketEncode.Output) : List Effect :=
  let send := SendPacket.reference i.send.capacity i.send.used i.send.destination i.send.padding out.wire
  (send.toList.map Effect.send) ++
    [.answered j (nonce i) (i.send.now + 1000),
     .resend (RequestsResend.reference i.mem i.layout (resendInput i keys send) (request i j))]

def finish (i : Input) (j : Nat) (pub : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) : List Effect :=
  [.install (selected i) (installation i keys),.advance (afterIV i),.advance (afterNonce i)] ++
    match PacketEncode.reference (packet i j pub keys sig) with
    | .error _ => []
    | .ok out => publish i j keys out

def authenticate (i : Input) (j : Nat) (pub : Vector UInt8 33) : List Effect :=
  match DeriveKeys.reference (derivation i j) with
  | none => []
  | some keys =>
    match IDSign.reference (signing i pub) with
    | .error _ => []
    | .ok sig => finish i j pub keys sig

/-- A challenge consumes at most one ephemeral scalar. A failed derivation
or signature retains that consumption without changing the deadline. -/
def reference (i : Input) : List Effect :=
  match waiting i with
  | none => []
  | some j =>
    .advance (afterKey i) :: match publicKey (ephemeral i) with
      | none => []
      | some pub => authenticate i j pub

end Discv5.OnWhoareyou
