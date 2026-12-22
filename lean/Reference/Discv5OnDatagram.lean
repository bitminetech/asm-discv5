import Reference.Discv5PacketDecode
import Reference.Discv5Action

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5 (NodeId Authdata)
open Discv5.PacketDecode (Header)

abbrev Word := BitVec 64

/-- Preserve the entire port word supplied in the event. The DATAGRAM
    validation path checks the family and packet length only. -/
structure Endpoint where
  port : Word
  family : Word
  address : Vector UInt8 16

def Endpoint.byte (e : Endpoint) (k : Fin 32) : BitVec 8 :=
  if k.val < 8 then Action.littleByte e.port k.val
  else if k.val < 16 then Action.littleByte e.family (k.val - 8)
  else (e.address[k.val - 16]'(by omega)).toBitVec

def Endpoint.canonical (e : Endpoint) (k : Fin 32) : BitVec 8 :=
  if e.family = 4 ∧ 20 ≤ k.val then 0 else e.byte k

structure Input where
  node : NodeId
  sender : Endpoint
  packet : ByteArray

def Input.Valid (i : Input) : Prop :=
  (i.sender.family = 4 ∨ i.sender.family = 6) ∧ i.packet.size ≤ 1280

inductive Handler where
  | message | whoareyou | handshake
  deriving DecidableEq, Repr

def handler : Authdata → Handler
  | .message .. => .message
  | .whoareyou .. => .whoareyou
  | .handshake .. => .handshake

structure Delivery where
  sender : Fin 32 → BitVec 8
  packet : ByteArray
  header : Header

def Delivery.destination (d : Delivery) := handler d.header.authdata

/-- A failed envelope decode leaves the temporary endpoint and packet in
    scratch. It delivers nothing to the node. -/
def reference (i : Input) : Option Delivery :=
  (PacketDecode.reference i.node i.packet).map fun h =>
    ⟨i.sender.canonical,i.packet,h⟩

theorem dispatch (h : Header) :
    let flag := h.authdata.flag.toBitVec.zeroExtend 64
    handler h.authdata =
      if flag = 0 then .message else if flag = 1 then .whoareyou else .handshake := by
  cases h with
  | mk iv nonce auth associated => cases auth <;> rfl

theorem dropped (i : Input) :
    reference i = none ↔ PacketDecode.reference i.node i.packet = none := by
  simp [reference]

theorem delivery (i : Input) (d : Delivery) :
    reference i = some d ↔ PacketDecode.reference i.node i.packet = some d.header ∧
      d.sender = i.sender.canonical ∧ d.packet = i.packet := by
  cases d
  cases h : PacketDecode.reference i.node i.packet <;> simp [reference,h,eq_comm,and_comm,and_left_comm,and_assoc]

end Discv5.OnDatagram
