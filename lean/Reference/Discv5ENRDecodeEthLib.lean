import EthLib.Networking.Enr.Address
import EthLib.Cryptography.Hash.Keccak

namespace Discv5.ENRDecode

open EthLib.Networking.Enr
open EthLib.Serialization.Rlp (Item Codec lengthPrefix encode joinEncodings)
open EthLib.Cryptography.Hash.Keccak (keccak256)

def schemeV4 : ByteArray := ⟨#[0x76, 0x34]⟩

def keySecp256k1 : ByteArray := ⟨#[0x73, 0x65, 0x63, 0x70, 0x32, 0x35, 0x36, 0x6b, 0x31]⟩

structure CheckedRecord where
  record : Enr
  publicKey : ByteArray
  nodeId : Vector UInt8 32
  ipv4 : Option (Vector UInt8 4)
  udp4 : Option UInt16
  ipv6 : Option (Vector UInt8 16)
  udp6 : Option UInt16

def optionalField (value : Except EnrError (Option α)) : Option α :=
  match value with
  | .ok field => field
  | .error _ => none

/-- The ENR record decoder separates syntax from the v4 identity check.
The transport slots reflect only the individual address and port reads.
In particular a malformed optional transport value leaves its slot absent. -/
def checkV4Using
    (decompress : List UInt8 → Option (List UInt8))
    (verify : List UInt8 → List UInt8 → List UInt8 → Bool)
    (record : Enr) : Option CheckedRecord := do
  if record.signature.size ≠ 64 || record.pairs.length > 128 then none
  else if record.get KEY_ID ≠ some (.bytes schemeV4) then none
  else
    let .bytes key ← record.get keySecp256k1 | none
    if key.size ≠ 33 then none
    else
      let compressed := key.data.toList
      let point ← decompress compressed
      let content ← (EthLib.Serialization.Rlp.encode record.content).toOption
      let prehash := (keccak256 content).toArray.toList
      if !verify compressed prehash record.signature.data.toList then none
      else some {
        record
        publicKey := key
        nodeId := keccak256 ⟨point.toArray⟩
        ipv4 := optionalField (readAddress record KEY_IP 4)
        udp4 := optionalField (readPort record KEY_UDP)
        ipv6 := optionalField (readAddress record KEY_IP6 16)
        udp6 := optionalField (readPort record KEY_UDP6)
      }

/-- The scratch capacity selects a failure before the decoder accesses the input. -/
inductive Outcome
  | bufferTooSmall
  | invalidRecord
  | checked (record : CheckedRecord)

def referenceUsing (check : Enr → Option CheckedRecord) (capacity : Nat) (bytes : ByteArray) : Outcome :=
  if capacity < 10240 then .bufferTooSmall
  else
    match (EthLib.Networking.Enr.decode bytes).toOption.bind check with
    | none => .invalidRecord
    | some record => .checked record

structure PairSpan where
  keyOffset : Nat
  keyLength : Nat
  valueOffset : Nat
  valueLength : Nat
  valueKind : Nat

/-- Project the original offsets using canonical wire encodings. Byte
strings expose their payloads and list values expose their complete encoding. -/
def pairSpans (pairs : List (ByteArray × Item)) (start : Nat) :
    Except EthLib.Serialization.Rlp.RlpError (List PairSpan) :=
  match pairs with
  | [] => return []
  | (key, value) :: rest => do
    let keyEncoding ← encode (.bytes key)
    let valueEncoding ← encode value
    let valueStart := start + keyEncoding.size
    let keyOffset := valueStart - key.size
    let span :=
      match value with
      | .bytes data => ⟨keyOffset, key.size, valueStart + valueEncoding.size - data.size, data.size, 1⟩
      | .list _ => ⟨keyOffset, key.size, valueStart, valueEncoding.size, 2⟩
    return span :: (← pairSpans rest (valueStart + valueEncoding.size))

def recordSpans (record : Enr) : Except EthLib.Serialization.Rlp.RlpError (List PairSpan) := do
  let seq := Codec.toItem record.seq
  let encodedFields ← joinEncodings (.bytes record.signature :: seq :: flatten record.pairs)
  let header ← lengthPrefix .list encodedFields.size
  let signature ← encode (.bytes record.signature)
  let sequence ← encode seq
  pairSpans record.pairs (header.size + signature.size + sequence.size)

def littleEndian (width value : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (value / 256 ^ i)

def PairSpan.publish (span : PairSpan) : List UInt8 :=
  [span.keyOffset, span.keyLength, span.valueOffset, span.valueLength, span.valueKind, 0].flatMap
    (littleEndian 4)

/-- Only the four native presence bits are populated. The port fields are
separate and preserve the distinction between an absent port and port zero. -/
def CheckedRecord.presence (r : CheckedRecord) : Nat :=
  r.ipv4.isSome.toNat + 2 * r.udp4.isSome.toNat + 4 * r.ipv6.isSome.toNat + 8 * r.udp6.isSome.toNat

def addressField (room : Nat) (ip : Option (Vector UInt8 size)) : List UInt8 :=
  let bytes := ip.map (fun a => a.toArray.toList) |>.getD []
  bytes ++ List.replicate (room - bytes.length) 0

/-- The successful-call output, including reserved bytes and unused pair slots. -/
def CheckedRecord.publish (r : CheckedRecord) : Except EthLib.Serialization.Rlp.RlpError (List UInt8) := do
  let spans ← recordSpans r.record
  return r.nodeId.toArray.toList ++ r.publicKey.data.toList ++ List.replicate 7 0 ++
    littleEndian 8 r.record.seq.toNat ++ addressField 8 r.ipv4 ++
    littleEndian 8 (r.udp4.map UInt16.toNat |>.getD 0) ++ addressField 16 r.ipv6 ++
    littleEndian 8 (r.udp6.map UInt16.toNat |>.getD 0) ++ littleEndian 8 r.presence ++
    littleEndian 8 spans.length ++ spans.flatMap PairSpan.publish ++ List.replicate (24 * (128 - spans.length)) 0

theorem checkV4Using_checked {decompress verify record checked}
    (accepted : checkV4Using decompress verify record = some checked) :
    checked.record = record ∧ record.signature.size = 64 ∧ record.pairs.length ≤ 128 ∧
      record.get KEY_ID = some (.bytes schemeV4) ∧
      record.get keySecp256k1 = some (.bytes checked.publicKey) ∧ checked.publicKey.size = 33 := by
  unfold checkV4Using at accepted
  split at accepted
  · contradiction
  next sizes =>
    split at accepted
    · contradiction
    next identity =>
      match keyAt : record.get keySecp256k1 with
      | none => simp [keyAt] at accepted
      | some (.list _) => simp [keyAt] at accepted
      | some (.bytes key) =>
        simp only [keyAt, bind, Option.bind] at accepted
        split at accepted
        · contradiction
        next keySize =>
          cases pointAt : decompress key.data.toList with
          | none => simp [pointAt] at accepted
          | some point =>
            cases wireAt : encode record.content with
            | error _ => simp [pointAt, wireAt, Except.toOption] at accepted
            | ok wire =>
              simp only [pointAt, wireAt, Except.toOption] at accepted
              split at accepted
              · contradiction
              · cases accepted
                simp_all

private theorem pairSpans_length {pairs : List (ByteArray × Item)} {start : Nat}
    {spans : List PairSpan} (ok : pairSpans pairs start = .ok spans) :
    spans.length = pairs.length := by
  induction pairs generalizing start spans with
  | nil =>
    simp [pairSpans, pure, Except.pure] at ok
    simp [← ok]
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    cases ek : encode (.bytes key) with
    | error _ => simp [pairSpans, ek, bind, Except.bind] at ok
    | ok keyEncoding =>
      cases ev : encode value with
      | error _ => simp [pairSpans, ek, ev, bind, Except.bind] at ok
      | ok valueEncoding =>
        cases er : pairSpans rest (start + keyEncoding.size + valueEncoding.size) with
        | error _ => simp [pairSpans, ek, ev, er, bind, Except.bind] at ok
        | ok tail =>
          simp [pairSpans, ek, ev, er, bind, Except.bind, pure, Except.pure] at ok
          subst spans
          simp [ih er]

theorem recordSpans_length {record : Enr} {spans : List PairSpan}
    (ok : recordSpans record = .ok spans) :
    spans.length = record.pairs.length := by
  unfold recordSpans at ok
  repeat'
    first
    | (split at ok; next => contradiction)
    | simp only [bind, Except.bind] at ok
  exact pairSpans_length ok

private theorem addressField_length (room size : Nat) (fits : size ≤ room)
    (ip : Option (Vector UInt8 size)) : (addressField room ip).length = room := by
  cases ip <;> simp [addressField]
  omega

private theorem PairSpan.publish_length (span : PairSpan) : span.publish.length = 24 := by
  simp [PairSpan.publish, littleEndian]

private theorem flatMap_publish_length (spans : List PairSpan) :
    (spans.flatMap PairSpan.publish).length = 24 * spans.length := by
  induction spans with
  | nil => rfl
  | cons span rest ih =>
    simp only [List.flatMap_cons, List.length_append, PairSpan.publish_length, ih, List.length_cons]
    omega

theorem CheckedRecord.publish_length {decompress verify record checked output}
    (accepted : checkV4Using decompress verify record = some checked)
    (published : checked.publish = .ok output) : output.length = 3208 := by
  obtain ⟨original, _, cap, _, _, keySize⟩ := checkV4Using_checked accepted
  cases spanAt : recordSpans checked.record with
  | error _ => simp [CheckedRecord.publish, spanAt, bind, Except.bind] at published
  | ok spans =>
    have spanCount := recordSpans_length spanAt
    rw [original] at spanCount
    have pointSize : checked.nodeId.toArray.toList.length = 32 := by simp
    have keyLength : checked.publicKey.data.toList.length = 33 := keySize
    have ipv4 := addressField_length 8 4 (by decide) checked.ipv4
    have ipv6 := addressField_length 16 16 (by decide) checked.ipv6
    simp only [CheckedRecord.publish, spanAt, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at published
    rw [← published]
    simp only [List.length_append, pointSize, keyLength, List.length_replicate, List.length_map,
      List.length_range, littleEndian, ipv4, ipv6, flatMap_publish_length]
    omega

end Discv5.ENRDecode
