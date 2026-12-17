import Proofs.Discv5LoadBE
import ImportedProofs.Discv5ENRDecode.ARM64OptionalFieldNames
import ImportedProofs.Discv5ENRDecode.LockedOptionalFields
import Proofs.Discv5SessionPutARM64WordBytes

namespace Discv5.ENRDecode.ARM64

open Arm64
open Rlp.Reference
open EthLib.Serialization.Rlp
open EthLib.Networking.Enr (KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)
open Discv5.Copy.ARM64 (readBytes readBytes_append readBytes_length copy_word)

set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

private theorem inputBytes_readBytes (m : Memory) (p : BitVec 64) (n : Nat) :
    Discv5.LoadBE.ARM64.inputBytes m p n = (readBytes m p n).map UInt8.ofBitVec := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Discv5.LoadBE.ARM64.inputBytes, readBytes, List.map_cons, ih]

theorem nativePortValue {m encoded off wire row} {s : State}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (mem : s.mem = m) (ptr : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (width : (s.readReg64 .x11).toNat = row.length) :
    optionalPortItem (.bytes (wireRowBytes wire row)) =
      if portValueValid s then some (UInt16.ofNat (Discv5.LoadBE.reference
        (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) (s.readReg64 .x11).toNat))) else none := by
  let data := wireRowBytes wire row
  have len : data.size = row.length := rowBytesLength fit
  have payload : Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) (s.readReg64 .x11).toNat =
      data.data.toList := by
    rw [inputBytes_readBytes, mem, ptr, width]
    exact copiedWireInterval input fit
  have leading : row.length = 0 ∨ s.mem.read8 (s.readReg64 .x10) ≠ 0#8 ↔
      data.data.toList.head? ≠ some 0 := by
    by_cases empty : row.length = 0
    · have noBytes : data.data.toList.length = 0 := by rw [Array.length_toList]; exact len.trans empty
      simp [empty, List.length_eq_zero_iff.mp noBytes]
    · have atHead : 0 < data.data.toList.length := by
        rw [Array.length_toList]
        change 0 < data.size
        omega
      have byte := rowByte input fit 0 atHead
      rw [readPayload, BitVec.add_zero] at byte
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem atHead, mem, ptr, byte]
      simp only [empty, false_or]
      change ¬ (data.data.toList[0]).toBitVec = (0 : UInt8).toBitVec ↔ _
      rw [UInt8.toBitVec_inj]
      exact not_congr (Iff.intro (congrArg some) Option.some.inj)
  rw [optionalPort_bytes, payload]
  simp only [portValueValid, width]
  change (if data.size ≤ 2 ∧ data.data.toList.head? ≠ some 0 then
    some (UInt16.ofNat (Discv5.LoadBE.reference data.data.toList)) else none) = _
  simp only [len, leading]

theorem nativePortWord {m encoded off wire row} {s : State}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (mem : s.mem = m) (ptr : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (width : (s.readReg64 .x11).toNat = row.length) (valid : portValueValid s) :
    ∃ value, optionalPortItem (.bytes (wireRowBytes wire row)) = some value ∧
      BitVec.ofNat 64 (Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem
        (s.readReg64 .x10) (s.readReg64 .x11).toNat)) = BitVec.ofNat 64 value.toNat := by
  let bytes := Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x10) (s.readReg64 .x11).toNat
  let n := Discv5.LoadBE.reference bytes
  have size : bytes.length ≤ 2 := by
    simp only [bytes, inputBytes_readBytes, List.length_map, readBytes_length]
    exact valid.1
  have bound := Discv5.LoadBE.reference_lt bytes
  have fit16 : n < 65536 := Nat.lt_of_lt_of_le bound
    ((Nat.pow_le_pow_right (n := 256) (by decide) size).trans_eq (by decide))
  have decoded := nativePortValue input fit mem ptr width
  rw [if_pos valid] at decoded
  refine ⟨UInt16.ofNat n, decoded, ?_⟩
  change BitVec.ofNat 64 n = BitVec.ofNat 64 (UInt16.ofNat n).toNat
  change BitVec.ofNat 64 n = BitVec.ofNat 64 (n % 65536)
  rw [Nat.mod_eq_of_lt fit16]

private theorem copy32 (m : Memory) (out src : BitVec 64) :
    m.write32 out (m.read32 src) = m.writeBytes out (readBytes m src 4) := by
  simp only [Memory.write32, Memory.read32, Memory.writeBytes, readBytes, BitVec.extractLsb'_append_eq_ite]
  simp [BitVec.add_assoc]

theorem nativeIPv4Write {m encoded off wire row} {s : State}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (mem : s.mem = m) (ptr : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (width : row.length = 4) (out : BitVec 64) :
    ∃ value : Vector UInt8 4, optionalAddressItem 4 (.bytes (wireRowBytes wire row)) = some value ∧
      m.write32 out (s.mem.read32 (s.readReg64 .x10)) =
        m.writeBytes out (value.toArray.toList.map UInt8.toBitVec) := by
  let data := wireRowBytes wire row
  have len : data.size = 4 := (rowBytesLength fit).trans width
  refine ⟨⟨data.data, len⟩, ?_, ?_⟩
  · rw [optionalAddress_bytes, dif_pos len]
  · rw [mem, ptr, copy32]
    have payload := copiedWireInterval input fit
    rw [width] at payload
    have bytes := congrArg (List.map UInt8.toBitVec) payload
    simpa [data, wireRowBytes, width, List.map_map, Function.comp_def] using
      congrArg (m.writeBytes out) bytes

theorem nativeIPv6Write {m encoded off wire row} {s : State}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (mem : s.mem = m) (ptr : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (width : row.length = 16) (out : BitVec 64) :
    ∃ value : Vector UInt8 16, optionalAddressItem 16 (.bytes (wireRowBytes wire row)) = some value ∧
      ((m.write64 out (s.mem.read64 (s.readReg64 .x10))).write64
        (out + 8#64) (s.mem.read64 (s.readReg64 .x10 + 8#64))) =
        m.writeBytes out (value.toArray.toList.map UInt8.toBitVec) := by
  let data := wireRowBytes wire row
  let src := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  let front := readBytes m src 8
  let tail := readBytes m (src + 8#64) 8
  have len : data.size = 16 := (rowBytesLength fit).trans width
  refine ⟨⟨data.data, len⟩, ?_, ?_⟩
  · rw [optionalAddress_bytes, dif_pos len]
  · rw [mem, ptr, copy_word, Discv5.Bucket.ARM64.write64_bytes,
      Discv5.SessionPut.ARM64.word_bytes_read64]
    change (m.writeBytes out front).writeBytes (out + 8#64) tail = _
    rw [show out + 8#64 = out + BitVec.ofNat 64 front.length by simp [front, readBytes_length],
      ← Discv5.Copy.ARM64.writeBytes_append]
    have payload := copiedWireInterval input fit
    rw [width] at payload
    have bytes := congrArg (List.map UInt8.toBitVec) payload
    have joined : front ++ tail = readBytes m src 16 := (readBytes_append m src 8 8).symm
    rw [joined]
    simpa [src, data, wireRowBytes, width, List.map_map, Function.comp_def] using
      congrArg (m.writeBytes out) bytes

end Discv5.ENRDecode.ARM64
