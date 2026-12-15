import ImportedProofs.Discv5ENRDecode.RISCV64.ScanResult
import ImportedProofs.Discv5ENRDecode.LockedOptionalFields

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

inductive EndpointSlot
  | ipv4 | udp4 | ipv6 | udp6
  deriving DecidableEq

namespace EndpointSlot

def key : EndpointSlot → ByteArray
  | .ipv4 => KEY_IP
  | .udp4 => KEY_UDP
  | .ipv6 => KEY_IP6
  | .udp6 => KEY_UDP6

def offset : EndpointSlot → Nat
  | .ipv4 => 80
  | .udp4 => 88
  | .ipv6 => 96
  | .udp6 => 112

def width : EndpointSlot → Nat
  | .ipv4 => 4
  | .udp4 => 8
  | .ipv6 => 16
  | .udp6 => 8

def presence : EndpointSlot → BitVec 64
  | .ipv4 => 1
  | .udp4 => 2
  | .ipv6 => 4
  | .udp6 => 8

def decode : EndpointSlot → Item → Option (List UInt8)
  | .ipv4 => fun item => (optionalAddressItem 4 item).map fun addr => addr.toArray.toList
  | .ipv6 => fun item => (optionalAddressItem 16 item).map fun addr => addr.toArray.toList
  | .udp4 | .udp6 => fun item => (optionalPortItem item).map fun port => littleEndian 8 port.toNat

end EndpointSlot

def EndpointBytes := EndpointSlot → Option (List UInt8)

def EndpointBytes.withSlot (prior : EndpointBytes) (slot : EndpointSlot) (bytes : List UInt8) : EndpointBytes :=
  fun key => if key = slot then some bytes else prior key

def EndpointBytes.mask (expected : EndpointBytes) : BitVec 64 :=
  (if (expected .ipv4).isSome then 1#64 else 0#64) |||
  (if (expected .udp4).isSome then 2#64 else 0#64) |||
  (if (expected .ipv6).isSome then 4#64 else 0#64) |||
  (if (expected .udp6).isSome then 8#64 else 0#64)

theorem EndpointBytes.withSlot_mask (prior : EndpointBytes) (slot : EndpointSlot) (bytes : List UInt8) :
    (prior.withSlot slot bytes).mask = prior.mask ||| slot.presence := by
  cases slot <;> unfold EndpointBytes.mask EndpointBytes.withSlot EndpointSlot.presence <;>
    simp (config := {decide := true}) only [ite_true, ite_false, Option.isSome_some] <;>
    generalize (prior .ipv4).isSome = ip <;> generalize (prior .udp4).isSome = udp <;>
    generalize (prior .ipv6).isSome = ip6 <;> generalize (prior .udp6).isSome = udp6 <;>
    cases ip <;> cases udp <;> cases ip6 <;> cases udp6 <;> decide

def lookupEndpoint (pairs : List (ByteArray × Item)) (slot : EndpointSlot) : Option (List UInt8) :=
  ((pairs.find? (fun p => p.1 = slot.key)).map Prod.snd).bind slot.decode

def endpointsAfter (prior : EndpointBytes) (pairs : List (ByteArray × Item)) : EndpointBytes :=
  fun slot => (lookupEndpoint pairs slot).orElse (fun _ => prior slot)

theorem lookupEndpoint_cons {key : ByteArray} {item : Item} {rest : List (ByteArray × Item)} {slot : EndpointSlot} :
    lookupEndpoint ((key,item) :: rest) slot =
      if key = slot.key then slot.decode item else lookupEndpoint rest slot := by
  unfold lookupEndpoint
  by_cases same : key = slot.key <;> simp [same]

theorem noDuplicateEndpoint {key : ByteArray} {item : Item} {rest : List (ByteArray × Item)}
    (ordered : ((key,item) :: rest).Pairwise (fun a b => keyLt a.1 b.1)) {slot : EndpointSlot}
    (same : key = slot.key) : lookupEndpoint rest slot = none := by
  unfold lookupEndpoint
  cases found : (rest.find? (fun p => p.1 = slot.key)).map Prod.snd with
  | none => rfl
  | some value =>
    have occurs := (pairLookup (List.pairwise_cons.mp ordered).2).mp found
    have strict := (List.pairwise_cons.mp ordered).1 (slot.key,value) occurs
    unfold keyLt at strict
    change key.data.toList < slot.key.data.toList at strict
    rw [same] at strict
    exact False.elim (List.lt_irrefl _ strict)

def checkedEndpointBytes (checked : CheckedRecord) : EndpointBytes
  | .ipv4 => checked.ipv4.map (fun addr => addr.toArray.toList)
  | .udp4 => checked.udp4.map (fun port => littleEndian 8 port.toNat)
  | .ipv6 => checked.ipv6.map (fun addr => addr.toArray.toList)
  | .udp6 => checked.udp6.map (fun port => littleEndian 8 port.toNat)

theorem endpointsAfter_checked {capacity wire checked}
    (success : reference capacity wire = .checked checked) :
    endpointsAfter (fun _ => none) checked.record.pairs = checkedEndpointBytes checked := by
  obtain ⟨ip, udp, ip6, udp6⟩ := reference_checked_optional success
  rw [optionalAddress_lookup] at ip ip6
  rw [optionalPort_lookup] at udp udp6
  funext slot
  cases slot <;> simp [endpointsAfter, lookupEndpoint, checkedEndpointBytes, EndpointSlot.decode,
    Enr.get, EndpointSlot.key, ip, ip6, udp, udp6, Option.map_bind] <;> rfl

theorem checkedEndpointMask (checked : CheckedRecord) :
    (checkedEndpointBytes checked).mask = BitVec.ofNat 64 checked.presence := by
  unfold EndpointBytes.mask CheckedRecord.presence
  simp only [checkedEndpointBytes, Option.isSome_map]
  generalize checked.ipv4.isSome = ip
  generalize checked.udp4.isSome = udp
  generalize checked.ipv6.isSome = ip6
  generalize checked.udp6.isSome = udp6
  cases ip <;> cases udp <;> cases ip6 <;> cases udp6 <;> decide

end Discv5.ENRDecode.RISCV64
