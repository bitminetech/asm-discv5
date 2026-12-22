import Reference.Discv5Action
import Reference.Discv5ShellSockaddr

namespace Discv5.SendPacket

open EthLib.Networking.Enr (Endpoint)

def kind : BitVec 64 := 1
def endpointOffset : Nat := 16
def lengthOffset : Nat := 48
def dataOffset : Nat := 56
def length (n : Nat) : Nat := ((dataOffset + n + 7) / 8) * 8

/-- Core endpoints retain the full ABI port field when forwarded to a queue.
    The shell adapter supplies the UDP value and zeroes the upper six bytes. -/
structure Destination where
  udp : ShellSockaddr.UDPEndpoint
  upper : BitVec 48

instance : Coe ShellSockaddr.UDPEndpoint Destination := ⟨fun e => ⟨e,0⟩⟩

def Destination.wellFormed (d : Destination) := d.udp.wellFormed

def Destination.port (d : Destination) : BitVec 64 :=
  match d.udp with
  | .ipv4 _ p | .ipv6 _ p => d.upper ++ p.toBitVec

theorem udp_port (e : ShellSockaddr.UDPEndpoint) :
    (e : Destination).port =
      match e with
      | .ipv4 _ p | .ipv6 _ p => p.toBitVec.zeroExtend 64 := by
  cases e with
  | ipv4 _ p | ipv6 _ p =>
    exact (BitVec.setWidth_eq_append (x := p.toBitVec) (w := 64) (by decide)).symm

private def endpointByte {n : Nat} (ip : Vector UInt8 n) (family : BitVec 64)
    (port : BitVec 64) (padding : Fin 32 → UInt8) (i : Fin 32) : BitVec 8 :=
  if i.val < 8 then Action.littleByte port i.val
  else if i.val < 16 then Action.littleByte family (i.val - 8)
  else if i.val < 16 + n then ip.toArray[i.val - 16]!.toBitVec
  else (padding i).toBitVec

/-- The core ABI copies all 32 endpoint bytes, including caller-supplied IPv4
padding. The address and low 16 port bits come from the typed UDP endpoint. -/
def endpointBytes (endpoint : Destination)
    (padding : Fin 32 → UInt8) : Fin 32 → BitVec 8 :=
  match endpoint.udp with
  | .ipv4 e _ => endpointByte e.ip 4 endpoint.port padding
  | .ipv6 e _ => endpointByte e.ip 6 endpoint.port padding

structure Send where
  reservation : Action.Reservation
  destination : Destination
  padding : Fin 32 → UInt8
  packet : ByteArray

def reference (capacity used : Nat) (destination : Destination)
    (padding : Fin 32 → UInt8) (packet : ByteArray) : Option Send :=
  (Action.reference capacity used (length packet.size) kind).map fun r =>
    ⟨r, destination, padding, packet⟩

end Discv5.SendPacket
