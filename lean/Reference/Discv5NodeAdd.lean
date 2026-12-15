import Reference.Discv5ENRDecodeEthLib
import Reference.Discv5Bucket
import Reference.Discv5ENREndpointEthLib
import Reference.Discv5IPFits
import Reference.Discv5NodeCount
import Reference.Discv5NodeFind

namespace Discv5.NodeAdd

abbrev Word := BitVec 64
abbrev NodeId := Discv5.LogDistance.NodeId

open EthLib.Networking.Enr (Enr EnrError KEY_IP KEY_IP6 KEY_UDP KEY_UDP6 readAddress readPort)
open Discv5.ENREndpoint (Endpoint projectEndpoints)

open Discv5.ENRDecode (optionalField)
open Discv5.ENREndpoint (RecordFields nativeIPv4 addressWord nativePort)

/-- Each reader returns the slot published by the ENR decoder. Invalid
optional entries leave that slot absent without hiding the other family. -/
structure RoutingLayout (r : Enr) (f : RecordFields)
    (ip : Option (Vector UInt8 4)) (ip6 : Option (Vector UInt8 16))
    (udp udp6 : Option UInt16) : Prop where
  readIp : optionalField (readAddress r KEY_IP 4) = ip
  readIp6 : optionalField (readAddress r KEY_IP6 16) = ip6
  readUdp : optionalField (readPort r KEY_UDP) = udp
  readUdp6 : optionalField (readPort r KEY_UDP6) = udp6
  hasIp : f.presence[0] = ip.isSome
  hasIp6 : f.presence[2] = ip6.isSome
  hasUdp : f.presence[1] = udp.isSome
  hasUdp6 : f.presence[3] = udp6.isSome
  valuesIp : ∀ a, ip = some a → f.ip4 = nativeIPv4 a
  valuesIp6Low : ∀ a, ip6 = some a → f.ip6Low = addressWord a.toArray 0 8
  valuesIp6High : ∀ a, ip6 = some a → f.ip6High = addressWord a.toArray 8 8
  valuesUdp : ∀ p, udp = some p → f.port4 = nativePort p
  valuesUdp6 : ∀ p, udp6 = some p → f.port6 = nativePort p

/-- A malformed optional value is local to its field. Keep the EthLib
success branch unchanged, and resume at the next field on failure. -/
def routingRead (v : Except EnrError (Option α)) : Except EnrError (Option α) :=
  match v with
  | .ok x => .ok x
  | .error _ => .ok none

/-- TCP and QUIC do not affect admission. When the separate UDP6
slot is absent, IPv6 inherits the IPv4 port, including a zero port. -/
def udpProjection (record : Enr) : Except EnrError (Word × Endpoint) := do
  let ip4 ← routingRead (readAddress record KEY_IP 4)
  let ip6 ← routingRead (readAddress record KEY_IP6 16)
  let udp4 ← routingRead (readPort record KEY_UDP)
  let udp6 ← routingRead (readPort record KEY_UDP6)
  return projectEndpoints (ip4.map (⟨·, none, udp4, none⟩),
    ip6.map (⟨·, none, udp6.or udp4, none⟩))

def idBytes (value : NodeId) (i : Nat) : BitVec 8 :=
  value.extractLsb' (8*(31-i)) 8

structure Slot where
  id : NodeId
  marker : BitVec 8
  bucket : BitVec 8
  sequence : Word
  added : Word
  endpoint : Endpoint

structure Table where
  localId : NodeId
  address : Word
  now : Word
  nextRefresh : Word
  policy : Discv5.IPFits.Policy
  slots : Nat → Slot

structure CheckedRecord where
  enr : Enr
  id : NodeId
  publicKey : Vector UInt8 33
  bytes : List UInt8

def Slot.countView (slot : Slot) : Discv5.Reference.NodeCount.Slot :=
  ⟨slot.marker,slot.bucket,slot.added⟩

def Slot.findView (slot : Slot) : Discv5.NodeFind.Slot :=
  ⟨slot.marker,idBytes slot.id⟩

def subnetEndpoint (ep : Endpoint) : Discv5.IPFits.Endpoint :=
  ⟨ep.family,⟨ep.low,ep.high⟩⟩

def slotAddress (table : Table) (i : Nat) : Word :=
  Discv5.Reference.NodeCount.slotAddress table.address i

def ipSlots (table : Table) : List Discv5.IPFits.Slot :=
  (List.range Discv5.Reference.NodeCount.slots).map fun i =>
    let slot := table.slots i
    ⟨slotAddress table i,slot.marker != 0,slot.bucket,subnetEndpoint slot.endpoint⟩

def fits (table : Table) (ep : Endpoint) (bucket excluded : Word) : Bool :=
  Discv5.IPFits.reference table.policy (subnetEndpoint ep) bucket excluded (ipSlots table) != 0

inductive Decision where
  | omit
  | retain (index : Nat)
  | refresh (index : Nat) (endpoint : Endpoint)
  | install (index : Nat) (marker bucket : BitVec 8) (endpoint : Endpoint)

def selectFree (table : Table) (bucket : Word) (ep : Endpoint) : Decision :=
  let members := Discv5.Reference.NodeCount.count (fun i => (table.slots i).countView) bucket 1
  if members.count < 16 then
    match members.free with
    | none => .omit
    | some i => .install i 1 (bucket.truncate 8) ep
  else
    let replacements := Discv5.Reference.NodeCount.count (fun i => (table.slots i).countView) bucket 2
    let selected := if replacements.count < 10 then replacements.free else replacements.oldest
    match selected with
    | none => .omit
    | some i => .install i 2 (bucket.truncate 8) ep

def reference (table : Table) (record : CheckedRecord) : Decision :=
  match udpProjection record.enr with
  | .error _ => .omit
  | .ok (selected,ep) =>
    if selected = 0 ∨ table.localId = record.id then .omit
    else
      match Discv5.NodeFind.reference (fun i => (table.slots i).findView) (idBytes record.id) with
      | some i =>
        let slot := table.slots i
        if slot.sequence.toNat < record.enr.seq.toNat &&
            fits table ep (slot.bucket.zeroExtend 64) (slotAddress table i)
        then .refresh i ep else .retain i
      | none =>
        let bucket := BitVec.ofNat 64 (Discv5.Bucket.reference table.localId record.id)
        if fits table ep bucket 0 then selectFree table bucket ep else .omit

def refreshTime (table : Table) : Word :=
  if table.nextRefresh = 0 then table.now + 1000 else table.nextRefresh

/-- Node-slot byte effects. A newly allocated or recycled slot begins
zeroed. An updated slot retains all fields outside the newly copied data. -/
def endpointByte (ep : Endpoint) (off : Nat) : UInt8 :=
  let word := if off < 8 then ep.port else if off < 16 then ep.family else if off < 24 then ep.low else ep.high
  UInt8.ofBitVec (word.extractLsb' (8*(off%8)) 8)

def wordByte (word : Word) (off : Nat) : UInt8 :=
  UInt8.ofBitVec (word.extractLsb' (8*off) 8)

def setPayload (record : CheckedRecord) (ep : Endpoint) (prior : Nat → UInt8) (off : Nat) : UInt8 :=
  if off<32 then UInt8.ofBitVec (idBytes record.id off)
  else if off<65 then record.publicKey.toArray[off-32]!
  else if 72≤off ∧ off<104 then endpointByte ep (off-72)
  else if 112≤off ∧ off<120 then wordByte (BitVec.ofNat 64 record.enr.seq.toNat) (off-112)
  else if 136≤off ∧ off<144 then wordByte (BitVec.ofNat 64 record.bytes.length) (off-136)
  else if 144≤off ∧ off<144+record.bytes.length then record.bytes[off-144]!
  else prior off

def installSlot (table : Table) (record : CheckedRecord) (marker bucket : BitVec 8) (ep : Endpoint)
    (off : Nat) : UInt8 :=
  setPayload record ep (fun i =>
    if i=104 then UInt8.ofBitVec marker
    else if i=105 then UInt8.ofBitVec bucket
    else if 120≤i ∧ i<128 then wordByte table.now (i-120)
    else if 128≤i ∧ i<136 then wordByte table.now (i-128)
    else 0) off

end Discv5.NodeAdd
