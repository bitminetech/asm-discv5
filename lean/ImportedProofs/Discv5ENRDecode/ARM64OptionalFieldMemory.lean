import ImportedProofs.Discv5ENRDecode.ARM64OptionalFieldValues
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationFrames

namespace Discv5.ENRDecode.ARM64

open Arm64
open Rlp.Reference
open EthLib.Serialization.Rlp
open EthLib.Networking.Enr (KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

def orPresence (m initial : Memory) (out : BitVec 64) (mask : BitVec 64) : Memory :=
  m.write64 (out + 120#64) (initial.read64 (out + 120#64) ||| mask)

def optionalAddressMemory (m : Memory) (out : BitVec 64) (off : Nat) (mask : BitVec 64)
    {width : Nat} (address : Option (Vector UInt8 width)) : Memory :=
  match address with
  | none => m
  | some value => orPresence (m.writeBytes (out + BitVec.ofNat 64 off) (value.toArray.toList.map UInt8.toBitVec)) m out mask

def optionalPortMemory (m : Memory) (out : BitVec 64) (slot : PortSlot) (port : Option UInt16) : Memory :=
  match port with
  | none => m
  | some value => orPresence (m.write64 (out + BitVec.ofNat 64 slot.outputOffset)
      (BitVec.ofNat 64 value.toNat)) m out slot.presence

def optionalPairMemory (m : Memory) (out : BitVec 64) (key : ByteArray) (item : Item) : Memory :=
  if key = KEY_IP then optionalAddressMemory m out 80 1#64 (optionalAddressItem 4 item)
  else if key = KEY_IP6 then optionalAddressMemory m out 96 4#64 (optionalAddressItem 16 item)
  else if key = KEY_UDP then optionalPortMemory m out .udp4 (optionalPortItem item)
  else if key = KEY_UDP6 then optionalPortMemory m out .udp6 (optionalPortItem item)
  else m

private theorem bitVecWordWidth {s : State} {row : Record} (width : (s.readReg64 .x11).toNat = row.length) (n : Nat)
    (fits : n < 2 ^ 64) : s.readReg64 .x11 = BitVec.ofNat 64 n ↔ row.length = n := by
  rw [← BitVec.toNat_inj, width, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

private theorem nativeOptionalPort {m encoded off wire row} {s : State}
    (slot : PortSlot)
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (mem : s.mem = m) (ptr : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (width : (s.readReg64 .x11).toNat = row.length) :
    portFieldMemory slot s = optionalPortMemory s.mem (s.readReg64 .x21) slot (optionalPortItem (.bytes (wireRowBytes wire row))) := by
  by_cases valid : portValueValid s
  · obtain ⟨port, found, word⟩ := nativePortWord input fit mem ptr width valid
    simp [portFieldMemory, optionalPortMemory, valid, found, word, orPresence]
  · have absent := nativePortValue input fit mem ptr width
    rw [if_neg valid] at absent
    simp [portFieldMemory, optionalPortMemory, valid, absent]

theorem stringFieldOptionalOutput {s : State} {encoded off wire key value}
    (input : EncodedAt s.mem encoded off wire)
    (keyFits : key.offset + key.length ≤ wire.size) (valueFits : value.offset + value.length ≤ wire.size)
    (keyAt : s.readReg64 .x14 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 key.offset)
    (valueAt : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 value.offset)
    (keyWidth : (s.readReg64 .x15).toNat = key.length)
    (valueWidth : (s.readReg64 .x11).toNat = value.length)
    {i : Nat} (after : 80 ≤ i) (before : i < 128) :
    let a := s.readReg64 .x21 + BitVec.ofNat 64 i
    (stringFieldMemory s).cells a =
      (optionalPairMemory s.mem (s.readReg64 .x21) (wireRowBytes wire key) (.bytes (wireRowBytes wire value))).cells a := by
  let out := s.readReg64 .x21
  let keyData := wireRowBytes wire key
  obtain ⟨ip, ip6, udp, udp6⟩ := optionalFieldNames input keyFits rfl keyAt keyWidth
  have noneOther (tag : fieldCase s ≠ .ipv4) (notIPv6 : fieldCase s ≠ .ipv6) (notUDP : fieldCase s ≠ .udp4)
      (notUDP6 : fieldCase s ≠ .udp6) :
      optionalPairMemory s.mem out keyData (.bytes (wireRowBytes wire value)) = s.mem := by
    unfold optionalPairMemory
    rw [if_neg (fun eq => tag (ip.mpr eq).1), if_neg (fun eq => notIPv6 (ip6.mpr eq)),
      if_neg (fun eq => notUDP (udp.mpr eq)), if_neg (fun eq => notUDP6 (udp6.mpr eq))]
  have len : (wireRowBytes wire value).size = value.length := rowBytesLength valueFits
  have width4 := bitVecWordWidth valueWidth 4 (by decide)
  have width16 := bitVecWordWidth valueWidth 16 (by decide)
  cases tag : fieldCase s with
  | ipv4 =>
    by_cases name : s.mem.read16 (s.readReg64 .x14) = 0x7069#16
    · have readName := ip.mp ⟨tag, name⟩
      rw [optionalPairMemory, if_pos readName, stringFieldMemory, tag, ipv4FieldMemory]
      have condition : isIPv4 (s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 .x14)).zeroExtend 64)) ↔
          value.length = 4 := by
        simp [isIPv4, Reg.x9, Reg.x11, name, Arm64.State.readReg32, width4]
      by_cases size : value.length = 4
      · obtain ⟨address, found, write⟩ := nativeIPv4Write input valueFits rfl valueAt size (out + 80#64)
        simp only [if_pos (condition.mpr size), optionalAddressMemory, found, orPresence]
        change ((s.mem.write32 (out + 80#64) (s.mem.read32 (s.readReg64 .x10))).write64 _ _).cells _ = _
        rw [write]
        rfl
      · have absent : optionalAddressItem 4 (.bytes (wireRowBytes wire value)) = none := by
          rw [optionalAddress_bytes, dif_neg (by rwa [len])]
        rw [if_neg (fun h => size (condition.mp h)), absent]
        rfl
    · have noKey : optionalPairMemory s.mem out keyData (.bytes (wireRowBytes wire value)) = s.mem := by
        unfold optionalPairMemory
        rw [if_neg (fun eq => name (ip.mpr eq).2), if_neg (fun eq => by simpa [tag] using ip6.mpr eq),
          if_neg (fun eq => by simpa [tag] using udp.mpr eq), if_neg (fun eq => by simpa [tag] using udp6.mpr eq)]
      rw [stringFieldMemory, tag, ipv4FieldMemory, noKey]
      have rejected : ¬ isIPv4 (s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 .x14)).zeroExtend 64)) := by
        intro both
        have actual := both.1
        simp [Reg.x9, Arm64.State.readReg32] at actual
        change (s.mem.read16 (s.readReg64 .x14)).zeroExtend 32 = 0x7069#32 at actual
        apply name
        have low := congrArg (fun v : BitVec 32 => v.truncate 16) actual
        simpa using low
      rw [if_neg rejected]
      rfl
  | ipv6 =>
    have name := ip6.mp tag
    rw [optionalPairMemory, if_neg (fun eq => by simpa [tag] using (ip.mpr eq).1), if_pos name,
      stringFieldMemory, tag, ipv6FieldMemory]
    by_cases size : value.length = 16
    · obtain ⟨address, found, write⟩ := nativeIPv6Write input valueFits rfl valueAt size (out + 96#64)
      rw [if_pos (width16.mpr size), found]
      change (((s.mem.write64 (out + 96#64) _).write64 (out + 104#64) _).write64 _ _).cells _ = _
      have lane : out + 96#64 + 8#64 = out + 104#64 := by rw [BitVec.add_assoc]; rfl
      rw [← lane, write]
      rfl
    · have absent : optionalAddressItem 16 (.bytes (wireRowBytes wire value)) = none := by
        rw [optionalAddress_bytes, dif_neg (by rwa [len])]
      rw [if_neg (fun h => size (width16.mp h)), absent]
      rfl
  | udp4 =>
    rw [optionalPairMemory, if_neg (fun eq => by simpa [tag] using (ip.mpr eq).1),
      if_neg (fun eq => by simpa [tag] using ip6.mpr eq), if_pos (udp.mp tag), stringFieldMemory, tag]
    rw [nativeOptionalPort .udp4 input valueFits rfl valueAt valueWidth]
  | udp6 =>
    rw [optionalPairMemory, if_neg (fun eq => by simpa [tag] using (ip.mpr eq).1),
      if_neg (fun eq => by simpa [tag] using ip6.mpr eq), if_neg (fun eq => by simpa [tag] using udp.mpr eq),
      if_pos (udp6.mp tag), stringFieldMemory, tag]
    rw [nativeOptionalPort .udp6 input valueFits rfl valueAt valueWidth]
  | secp =>
    rw [stringFieldMemory, tag, secpFieldMemory, noneOther (by simp [tag]) (by simp [tag]) (by simp [tag]) (by simp [tag])]
    simp only
    split
    · apply Discv5.Copy.ARM64.writeBytes_outside
      rw [Discv5.Copy.ARM64.readBytes_length, show (s.readReg64 .x21) = out from rfl]
      have hit : Within (out + BitVec.ofNat 64 i) 1 (out + BitVec.ofNat 64 i) := ⟨0, by decide, by simp⟩
      intro copy
      exact differentSlices (a := 32) (n := 33) (b := i) (m := 1) (by omega) (by omega) copy hit
    · rfl
  | ignore | id | invalidId =>
    rw [stringFieldMemory, tag, noneOther (by simp [tag]) (by simp [tag]) (by simp [tag]) (by simp [tag])]

def EndpointAgreement (out : BitVec 64) (m n : Memory) : Prop :=
  ∀ i, 80 ≤ i → i < 128 → m.cells (out + BitVec.ofNat 64 i) = n.cells (out + BitVec.ofNat 64 i)

theorem EndpointAgreement.refl (out : BitVec 64) (m : Memory) : EndpointAgreement out m m :=
  fun _ _ _ => rfl

theorem EndpointAgreement.trans {out : BitVec 64} {m n o : Memory}
    (first : EndpointAgreement out m n) (rest : EndpointAgreement out n o) : EndpointAgreement out m o :=
  fun i lo hi => (first i lo hi).trans (rest i lo hi)

private theorem sameWriteBytes {m n : Memory} {p a : BitVec 64} (base : m.cells a = n.cells a)
    (bytes : List (BitVec 8)) :
    (m.writeBytes p bytes).cells a = (n.writeBytes p bytes).cells a := by
  induction bytes generalizing p m n with
  | nil => exact base
  | cons b tail ih =>
    simp only [Memory.writeBytes]
    apply ih
    by_cases atTarget : a = p
    · subst a
      have permissions : m.rawPerm p = n.rawPerm p := by simp [Memory.rawPerm, base]
      simp [Memory.write8, permissions]
    · simp [Memory.write8, atTarget, base]

private theorem EndpointAgreement.writes {out : BitVec 64} {m n : Memory}
    (same : EndpointAgreement out m n) (ptr : BitVec 64) (bytes : List (BitVec 8)) :
    EndpointAgreement out (m.writeBytes ptr bytes) (n.writeBytes ptr bytes) :=
  fun i lo hi => sameWriteBytes (same i lo hi) bytes

private theorem EndpointAgreement.word {out : BitVec 64} {m n : Memory}
    (same : EndpointAgreement out m n) :
    m.read64 (out + 120#64) = n.read64 (out + 120#64) := by
  have lane (i : Nat) (range : i < 8) :
      m.read8 (out + 120#64 + BitVec.ofNat 64 i) = n.read8 (out + 120#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, show 120#64 = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add]
    simp only [Memory.read8, same (120 + i) (by omega) (by omega)]
  unfold Memory.read64
  rw [lane 0 (by decide), lane 1 (by decide), lane 2 (by decide), lane 3 (by decide), lane 4 (by decide),
    lane 5 (by decide), lane 6 (by decide), lane 7 (by decide)]

private theorem optionalAddress_agrees {out : BitVec 64} {m n : Memory} {width : Nat}
    (same : EndpointAgreement out m n) (off : Nat) (mask : BitVec 64)
    (address : Option (Vector UInt8 width)) :
    EndpointAgreement out (optionalAddressMemory m out off mask address)
      (optionalAddressMemory n out off mask address) := by
  cases address with
  | none => exact same
  | some value =>
    simp only [optionalAddressMemory, orPresence, same.word, Discv5.Bucket.ARM64.write64_bytes]
    exact (same.writes _ _).writes _ _

private theorem optionalPort_agrees {out : BitVec 64} {m n : Memory}
    (same : EndpointAgreement out m n) (slot : PortSlot) (port : Option UInt16) :
    EndpointAgreement out (optionalPortMemory m out slot port) (optionalPortMemory n out slot port) := by
  cases port with
  | none => exact same
  | some value =>
    simp only [optionalPortMemory, orPresence, same.word, Discv5.Bucket.ARM64.write64_bytes]
    exact (same.writes _ _).writes _ _

theorem optionalPair_agrees {out : BitVec 64} {m n : Memory}
    (same : EndpointAgreement out m n) (key : ByteArray) (item : Item) :
    EndpointAgreement out (optionalPairMemory m out key item) (optionalPairMemory n out key item) := by
  unfold optionalPairMemory
  split
  · exact optionalAddress_agrees same _ _ _
  · split
    · exact optionalAddress_agrees same _ _ _
    · split
      · exact optionalPort_agrees same _ _
      · split
        · exact optionalPort_agrees same _ _
        · exact same

theorem optionalPair_list (m : Memory) (out : BitVec 64) (key : ByteArray) (items : List Item) :
    optionalPairMemory m out key (.list items) = m := by
  unfold optionalPairMemory
  have addr (size : Nat) : optionalAddressItem size (.list items) = none := rfl
  have port : optionalPortItem (.list items) = none := rfl
  simp only [addr, port, optionalAddressMemory, optionalPortMemory, ite_self]

end Discv5.ENRDecode.ARM64
