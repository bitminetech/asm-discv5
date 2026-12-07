import Reference.Discv5ENREndpointEthLib

namespace Discv5.ShellEndpoint

open Discv5.ENREndpoint (Endpoint addressWord nativePort)

/-- A value from an owned Linux socket-address buffer. IPv6 address words
contain address octets in native memory order. The family is host-endian,
whereas the two port octets are in network order. -/
structure Sockaddr where
  family : BitVec 16
  portHigh : UInt8
  portLow : UInt8
  ipv4 : BitVec 32
  ipv6Low : BitVec 64
  ipv6High : BitVec 64

def udpPort (s : Sockaddr) : UInt16 := UInt16.ofNat (256 * s.portHigh.toNat + s.portLow.toNat)

def ipv4Mapped (s : Sockaddr) : Bool := s.ipv6Low == 0#64 && s.ipv6High.truncate 32 == 0xffff0000#32

def wordOctet (word : BitVec w) (i : Nat) : UInt8 :=
  UInt8.ofBitVec (word.extractLsb' (8 * i) 8)

def ipv4Endpoint (word : BitVec 32) (port : UInt16) : EthLib.Networking.Enr.Endpoint 4 :=
  ⟨Vector.ofFn (fun i => wordOctet word i.val), none, some port, none⟩

def ipv6Endpoint (low high : BitVec 64) (port : UInt16) : EthLib.Networking.Enr.Endpoint 16 :=
  ⟨Vector.ofFn (fun i => if i.val < 8 then wordOctet low i.val else wordOctet high (i.val - 8)),
    none, some port, none⟩

def decoded (s : Sockaddr) : Option (Sum (EthLib.Networking.Enr.Endpoint 4) (EthLib.Networking.Enr.Endpoint 16)) :=
  if s.family = 2#16 then some (.inl (ipv4Endpoint s.ipv4 (udpPort s)))
  else if s.family = 10#16 then
    if ipv4Mapped s then some (.inl (ipv4Endpoint ((s.ipv6High >>> (32 : Nat)).truncate 32) (udpPort s)))
    else some (.inr (ipv6Endpoint s.ipv6Low s.ipv6High (udpPort s)))
  else none

/-- Native endpoint layout. Socket addresses can contain UDP port zero. On
unsupported families the adapter reports failure and retains the decoded port
in the otherwise zeroed result. -/
def reference (s : Sockaddr) : BitVec 64 × Endpoint :=
  match decoded s with
  | some (.inl endpoint) => (1, ⟨nativePort (endpoint.udp.getD 0), 4, addressWord endpoint.ip.toArray 0 4, 0⟩)
  | some (.inr endpoint) => (1, ⟨nativePort (endpoint.udp.getD 0), 6,
      addressWord endpoint.ip.toArray 0 8, addressWord endpoint.ip.toArray 8 8⟩)
  | none => (0, ⟨nativePort (udpPort s), 0, 0, 0⟩)

end Discv5.ShellEndpoint
