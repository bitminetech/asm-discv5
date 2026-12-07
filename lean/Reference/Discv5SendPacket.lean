import Reference.Discv5Action
import Reference.Discv5ShellSockaddr

namespace Discv5.SendPacket

open EthLib.Networking.Enr (Endpoint)

def kind : BitVec 64 := 1
def endpointOffset : Nat := 16
def lengthOffset : Nat := 48
def dataOffset : Nat := 56
def length (n : Nat) : Nat := ((dataOffset + n + 7) / 8) * 8

private def endpointByte {n : Nat} (ip : Vector UInt8 n) (family : BitVec 64)
    (port : UInt16) (padding : Fin 32 → UInt8) (i : Fin 32) : BitVec 8 :=
  if i.val < 8 then Action.littleByte (port.toBitVec.zeroExtend 64) i.val
  else if i.val < 16 then Action.littleByte family (i.val - 8)
  else if i.val < 16 + n then ip.toArray[i.val - 16]!.toBitVec
  else (padding i).toBitVec

/-- The core ABI copies all 32 endpoint bytes, including caller-supplied IPv4
padding. Only the address and UDP port are projected from the typed endpoint. -/
def endpointBytes (endpoint : ShellSockaddr.UDPEndpoint)
    (padding : Fin 32 → UInt8) : Fin 32 → BitVec 8 :=
  match endpoint with
  | .ipv4 e p => endpointByte e.ip 4 p padding
  | .ipv6 e p => endpointByte e.ip 6 p padding

structure Send where
  reservation : Action.Reservation
  destination : ShellSockaddr.UDPEndpoint
  padding : Fin 32 → UInt8
  packet : ByteArray

def reference (capacity used : Nat) (destination : ShellSockaddr.UDPEndpoint)
    (padding : Fin 32 → UInt8) (packet : ByteArray) : Option Send :=
  (Action.reference capacity used (length packet.size) kind).map fun r =>
    ⟨r, destination, padding, packet⟩

end Discv5.SendPacket
