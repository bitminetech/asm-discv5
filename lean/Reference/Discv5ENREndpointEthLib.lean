import Reference.Discv5ENREndpoint
import EthLib.Networking.Enr.Address

namespace Discv5.ENREndpoint

open EthLib.Networking.Enr (Enr EnrError KEY_IP KEY_IP6 KEY_UDP KEY_UDP6 readAddress readPort)

/-- Pack copied octets in native little-endian memory order. -/
def addressWord (bytes : Array UInt8) (start count : Nat) : BitVec 64 :=
  (List.range count).foldl
    (fun word i => word ||| (BitVec.ofNat 64 bytes[start + i]!.toNat <<< (8*i))) 0

def nativeIPv4 (ip : Vector UInt8 4) : BitVec 32 :=
  (addressWord ip.toArray 0 4).truncate 32

def nativePort (port : UInt16) : BitVec 64 := BitVec.ofNat 64 port.toNat

/-- Successful decoded reads account for the four native presence bits.
Absent keys may leave arbitrary payloads in their unused native slots. -/
structure DecodedLayout (r : Enr) (f : RecordFields)
    (ip : Option (Vector UInt8 4)) (ip6 : Option (Vector UInt8 16))
    (udp udp6 : Option UInt16) : Prop where
  readIp : readAddress r KEY_IP 4 = .ok ip
  readIp6 : readAddress r KEY_IP6 16 = .ok ip6
  readUdp : readPort r KEY_UDP = .ok udp
  readUdp6 : readPort r KEY_UDP6 = .ok udp6
  hasIp : f.presence[0] = ip.isSome
  hasIp6 : f.presence[2] = ip6.isSome
  hasUdp : f.presence[1] = udp.isSome
  hasUdp6 : f.presence[3] = udp6.isSome
  valuesIp : ∀ a, ip = some a → f.ip4 = nativeIPv4 a
  valuesIp6Low : ∀ a, ip6 = some a → f.ip6Low = addressWord a.toArray 0 8
  valuesIp6High : ∀ a, ip6 = some a → f.ip6High = addressWord a.toArray 8 8
  valuesUdp : ∀ p, udp = some p → f.port4 = nativePort p
  valuesUdp6 : ∀ p, udp6 = some p → f.port6 = nativePort p

def udpEndpoint4 (e : EthLib.Networking.Enr.Endpoint 4) : Option Endpoint := do
  let port ← e.udp
  if nativePort port = 0 then none
  else some ⟨nativePort port, 4, (nativeIPv4 e.ip).zeroExtend 64, 0⟩

def udpEndpoint6 (e : EthLib.Networking.Enr.Endpoint 16) : Option Endpoint := do
  let port ← e.udp
  if nativePort port = 0 then none
  else some ⟨nativePort port, 6, addressWord e.ip.toArray 0 8, addressWord e.ip.toArray 8 8⟩

/-- IPv4 priority and rejecting UDP zero are properties of the native ABI. -/
def projectEndpoints (pair : Option (EthLib.Networking.Enr.Endpoint 4) ×
    Option (EthLib.Networking.Enr.Endpoint 16)) : BitVec 64 × Endpoint :=
  match pair.1.bind udpEndpoint4 <|> pair.2.bind udpEndpoint6 with
  | some e => (1, e)
  | none => (0, Endpoint.empty)

def ethlibReference (r : Enr) : Except EnrError (BitVec 64 × Endpoint) :=
  r.endpoints.map projectEndpoints

end Discv5.ENREndpoint
