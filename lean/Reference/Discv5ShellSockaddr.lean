import EthLib.Networking.Enr.Address

namespace Discv5.ShellSockaddr

open EthLib.Networking.Enr (Endpoint)

inductive UDPEndpoint where
  | ipv4 (endpoint : Endpoint 4) (port : UInt16)
  | ipv6 (endpoint : Endpoint 16) (port : UInt16)

/-- The portable endpoint carries one present UDP port. TCP and QUIC fields
in the protocol endpoint have no representation in this socket adapter. -/
def UDPEndpoint.wellFormed : UDPEndpoint → Prop
  | .ipv4 endpoint port => endpoint.udp = some port
  | .ipv6 endpoint port => endpoint.udp = some port

inductive SockaddrABI where
  | linux | windows | macos

def header : SockaddrABI → Bool → List UInt8
  | .linux, false => [2, 0]
  | .linux, true => [10, 0]
  | .windows, false => [2, 0]
  | .windows, true => [23, 0]
  | .macos, false => [16, 2]
  | .macos, true => [28, 30]

def networkPort (port : UInt16) (offset : Nat) : UInt8 :=
  UInt8.ofBitVec (port.toBitVec.extractLsb' (8 * (1-offset)) 8)

structure Layout where
  length : Nat
  byte : Nat → UInt8

def encoded {n : Nat} (abi : SockaddrABI) (v6 : Bool) (ip : Vector UInt8 n)
    (port : UInt16) (ipStart : Nat) (mapped : Bool) : Layout :=
  ⟨if v6 then 28 else 16, fun i =>
    if i < 2 then (header abi v6)[i]!
    else if i < 4 then networkPort port (i-2)
    else if mapped && (i == 18 || i == 19) then 255
    else if ipStart ≤ i ∧ i < ipStart + n then ip.toArray[i-ipStart]!
    else 0⟩

/-- Socket ABI adapter. The output is the total 32-byte destination,
including the zero flowinfo, scope ID and padding. A family mismatch
returns zero and clears the destination. -/
def sockaddr (abi : SockaddrABI) (family : UInt64) (endpoint : UDPEndpoint) : Layout :=
  match endpoint with
  | .ipv4 e p =>
    if family == 4 then encoded abi false e.ip p 4 false
    else if family == 6 then encoded abi true e.ip p 20 true
    else ⟨0, fun _ => 0⟩
  | .ipv6 e p =>
    if family == 6 then encoded abi true e.ip p 8 false
    else ⟨0, fun _ => 0⟩

def Layout.bytes (layout : Layout) : List UInt8 := (List.range 32).map layout.byte

theorem sockaddr_length (abi : SockaddrABI) (family : UInt64) (endpoint : UDPEndpoint) :
    (sockaddr abi family endpoint).bytes.length = 32 := by simp [Layout.bytes]

end Discv5.ShellSockaddr
