import ImportedProofs.Discv5PacketEncodeReference
import ImportedProofs.Discv5RandomReference
import Reference.Discv5SessionFind
import Reference.Discv5SendPacket
import Reference.Discv5StoreBE

namespace Discv5.SendMessage

open EthLibPacket.Networking.Discv5 (NodeId)
open Random.Reference (outputByte finalCounter)

abbrev Word := BitVec 64

structure Session where
  slot : SessionFind.Slot
  counter : Word
  writeKey : Vector UInt8 16

structure Input where
  localId : NodeId
  peer : NodeId
  destination : ShellSockaddr.UDPEndpoint
  padding : Fin 32 → UInt8
  plaintext : ByteArray
  seed : Random.Reference.Key
  start : Word
  sessions : Nat → Session
  now : Word
  capacity : Nat
  used : Nat

def Input.idByte (i : Input) (j : Nat) := i.peer.toArray[j]!.toBitVec

def Input.endpointByte (i : Input) (j : Nat) : BitVec 8 :=
  if h : j < 32 then SendPacket.endpointBytes i.destination i.padding ⟨j,h⟩ else 0

def selected (i : Input) :=
  SessionFind.reference (fun j => (i.sessions j).slot) i.idByte i.endpointByte

/-- Each call starts a fresh SHA-256 block. A partial block never supplies
    bytes to the next call. -/
def draw (i : Input) (counter : Word) (size : Nat) : Vector UInt8 size :=
  Vector.ofFn fun j => outputByte i.seed counter j.val

structure Update where
  index : Nat
  counter : Word
  used : Word

structure Material where
  nonce : Vector UInt8 12
  key : Vector UInt8 16
  message : ByteArray
  next : Word
  update : Option Update

def session (i : Input) (j : Nat) : Material :=
  let count := (i.sessions j).counter + 1
  let cursor := finalCounter i.start 16
  let prefixBytes := EthLib.Base.ByteOrder.toBE 4 count.toNat
  ⟨prefixBytes ++ draw i cursor 8, (i.sessions j).writeKey, i.plaintext,
    finalCounter cursor 8, some ⟨j,count,i.now+1⟩⟩

def probe (i : Input) : Material :=
  let nonceStart := finalCounter i.start 16
  let keyStart := finalCounter nonceStart 12
  let dataStart := finalCounter keyStart 16
  ⟨draw i nonceStart 12,draw i keyStart 16,⟨(draw i dataStart 4).toArray⟩,
    finalCounter dataStart 4,none⟩

def material (i : Input) : Material :=
  match selected i with
  | none => probe i
  | some j => session i j

/-- Unused header fields have canonical values in the protocol reference.
    They are outside the ordinary-message authdata. -/
def packet (i : Input) (m : Material) : PacketEncode.Input where
  iv := draw i i.start 16
  nonce := m.nonce
  flag := 0
  source := i.localId
  identityNonce := Vector.replicate 16 0
  sequence := 0
  signature := Vector.replicate 64 0
  ephemeralKey := Vector.replicate 33 0
  record := .empty
  destination := i.peer
  key := m.key
  message := m.message
  capacity := 1304

structure Result where
  nonce : Vector UInt8 12
  next : Word
  update : Option Update
  send : Option SendPacket.Send

def enqueue (i : Input) (out : Except PacketEncode.Error PacketEncode.Output) :=
  match out with
  | .error _ => none
  | .ok o => SendPacket.reference i.capacity i.used i.destination i.padding o.wire

/-- The random cursor and any session update commit before encoding.
    Both survive packet rejection and action-buffer exhaustion. -/
def reference (i : Input) : Result :=
  let m := material i
  ⟨m.nonce,m.next,m.update,enqueue i (PacketEncode.reference (packet i m))⟩

end Discv5.SendMessage
