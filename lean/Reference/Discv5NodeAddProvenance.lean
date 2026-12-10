import Reference.Discv5NodeAdd
import EthLib.Cryptography.Hash.Keccak

namespace Discv5.NodeAdd

/-- The SEC 2 prime for the secp256k1 field. -/
def secp256k1Prime : Nat := 2^256 - 2^32 - 977

/-- Interpret a byte sequence in the network's big-endian order. -/
def bigEndianNat (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n b => n * 256 + b.toNat) 0

def pointX (point : Vector UInt8 64) : Nat :=
  bigEndianNat (point.toArray.toList.take 32)

def pointY (point : Vector UInt8 64) : Nat :=
  bigEndianNat (point.toArray.toList.drop 32)

def secpKeyName : ByteArray := ⟨#[0x73,0x65,0x63,0x70,0x32,0x35,0x36,0x6b,0x31]⟩
def v4Scheme : ByteArray := ⟨#[0x76,0x34]⟩

/-- Caller-established identity provenance of a v4 ENR. The point is the
64-byte big-endian x || y serialization, with SEC1 compressed-key prefix
and parity, the secp256k1 curve equation, and the Ethereum Keccak-256 node ID.
The isolated node-add proof does not establish that a decoder checks these
conditions or verifies the record signature; those are obligations of its caller. -/
def CheckedProvenance (record : CheckedRecord) : Prop :=
  EthLib.Networking.Enr.decode ⟨record.bytes.toArray⟩ = .ok record.enr ∧
  record.enr.get EthLib.Networking.Enr.KEY_ID = some (.bytes v4Scheme) ∧
  record.enr.get secpKeyName = some (.bytes ⟨record.publicKey.toArray⟩) ∧
  ∃ point : Vector UInt8 64,
    let x := pointX point
    let y := pointY point
    x < secp256k1Prime ∧ y < secp256k1Prime ∧
    y*y % secp256k1Prime = (x*x*x+7) % secp256k1Prime ∧
    record.publicKey.toArray[0]! = (if y % 2 = 0 then 2 else 3) ∧
    (∀ i < 32, record.publicKey.toArray[i+1]! = point.toArray[i]!) ∧
    (∀ i < 32, idBytes record.id i =
      (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨point.toArray⟩).toArray[i]!.toBitVec)

end Discv5.NodeAdd

namespace Discv5.NodeAdd

/-- A slot carries the identity and original bytes of a checked record when
its published identity, compressed key, and raw-record fields match it. -/
def PayloadProvenance (record : CheckedRecord) (slot : Nat → UInt8) : Prop :=
  CheckedProvenance record ∧
  (∀ i < 32, slot i = UInt8.ofBitVec (idBytes record.id i)) ∧
  (∀ i < 33, slot (32+i) = record.publicKey.toArray[i]!) ∧
  (∀ i < record.bytes.length, slot (144+i) = record.bytes[i]!)

theorem setPayload_provenance (record : CheckedRecord) (endpoint : Discv5.ENREndpoint.Endpoint)
    (prior : Nat → UInt8) (checked : CheckedProvenance record) :
    PayloadProvenance record (setPayload record endpoint prior) := by
  refine ⟨checked,?_,?_,?_⟩
  · intro i fit
    simp [setPayload,fit]
  · intro i fit
    simp [setPayload,show ¬32+i<32 by omega,show 32+i<65 by omega]
  · intro i fit
    simp [setPayload,show ¬144+i<32 by omega,show ¬144+i<65 by omega,
      show ¬(72≤144+i ∧ 144+i<104) by omega,
      show ¬(112≤144+i ∧ 144+i<120) by omega,
      show ¬(136≤144+i ∧ 144+i<144) by omega,
      show 144≤144+i ∧ 144+i<144+record.bytes.length by omega]

end Discv5.NodeAdd

namespace Discv5.NodeAdd

theorem installSlot_provenance (table : Table) (record : CheckedRecord)
    (marker bucket : BitVec 8) (endpoint : Discv5.ENREndpoint.Endpoint)
    (checked : CheckedProvenance record) :
    PayloadProvenance record (installSlot table record marker bucket endpoint) :=
  setPayload_provenance record endpoint _ checked

end Discv5.NodeAdd
