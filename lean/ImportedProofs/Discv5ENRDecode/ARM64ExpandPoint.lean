import ImportedProofs.Discv5ENRDecode.ARM64LockedRequiredFields
import ImportedProofs.Discv5ENRDecode.ARM64ExpandResult
import ImportedProofs.Discv5ENRDecode.ARM64ContentDigest
import ImportedProofs.Discv5ENRDecode.PointReference
import ImportedProofs.Discv5ENRDecode.Reference

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Copy.ARM64 (readBytes readBytes_length)
open Expand (SerialResult)
open Crypto.Secp256k1.Decompress.ARM64 (inputBytes inputBuffer outputBuffer agrees)
open Discv5.Hash.ARM64 (rawInput)
open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Keccak (keccak256)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

theorem nativeOctets (m : Memory) (p : BitVec 64) (n : Nat) :
    AES128GHASH.RV64.octets m p n = (readBytes m p n).map UInt8.ofBitVec := by
  apply List.ext_getElem
  · simp only [AES128GHASH.RV64.octets, List.length_map, List.length_range, readBytes_length]
  · intro i h _
    have inRange : i < n := by
      simpa only [AES128GHASH.RV64.octets, List.length_map, List.length_range] using h
    simp only [AES128GHASH.RV64.octets, List.getElem_map, List.getElem_range, copyByte _ _ _ _ inRange]

theorem decompressReadsPublishedKey {base target s}
    {key : ByteArray}
    (published : publishedKeyBytes s.mem (s.readReg64 .x21) = key.data.toList) :
    let call := decompressEntry base target (requiredKeysGate base s)
    (inputBytes call).toList = key.data.toList := by
  let call := decompressEntry base target (requiredKeysGate base s)
  have ptr : call.readReg64 .x0 = s.readReg64 .x21 + 32#64 := by
    simp (config := {decide := true}) [call, decompressEntry, requiredKeysGate, Reg.x0, Reg.x1, Reg.lr]
  have mem : call.mem = s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27) := rfl
  have keyBytes : (readBytes call.mem (call.readReg64 .x0) 33).map UInt8.ofBitVec = key.data.toList := by
    rw [ptr]
    change publishedKeyBytes call.mem (s.readReg64 .x21) = _
    rw [mem, publishedKeyBytes_write64 (off := 128) _ (by decide) (by decide)]
    exact published
  change (inputBytes call).toList = _
  simpa only [inputBytes,inputBuffer,Crypto.Secp256k1.LiftX.bytesAt,Vector.toList,
    List.toList_toArray,nativeOctets] using keyBytes

private theorem pointOutputRaw (call point : State) (bytes : Vector UInt8 64)
    (exactBytes : ∀ i : Fin 64,
      point.mem.read8 ((outputBuffer call).base + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec) :
    (rawInput point.mem (call.readReg64 .x1) 64).data.toList = bytes.toList := by
  apply List.ext_getElem
  · simp [rawInput]
  · intro i _ hi
    have small : i < 64 := by simpa using hi
    have eq := exactBytes ⟨i,small⟩
    simp only [outputBuffer] at eq
    simp only [rawInput, Array.getElem_toList, Vector.getElem_toArray, Vector.getElem_ofFn,
      Vector.getElem_toList]
    rw [eq]
    rfl

attribute [local irreducible] Crypto.Secp256k1.Decompress.reference inputBytes decompressKey

theorem decompressPointResult {base target s point}
    {key : ByteArray}
    (published : publishedKeyBytes s.mem (s.readReg64 .x21) = key.data.toList)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point) :
    let after := decompressReturnGate base point
    (point.readReg64 .x0 ≠ 0 ↔ decompressKey key.data.toList = none) ∧
    ∀ xy, decompressKey key.data.toList = some xy →
      (rawInput after.mem (after.readReg64 .x20 + 376) 64).data.toList = xy := by
  let call := decompressEntry base target (requiredKeysGate base s)
  let after := decompressReturnGate base point
  have keyBytes : (inputBytes call).toList = key.data.toList :=
    decompressReadsPublishedKey (base := base) (target := target) published
  have referenceEq := Discv5.IDVerify.Supplier.point_reference (inputBytes call)
  rw [keyBytes] at referenceEq
  have result : agrees call (point.readReg64 .x0) point.mem := serial.result
  unfold agrees at result
  rw [← referenceEq]
  cases answer : Crypto.Secp256k1.Decompress.reference (inputBytes call) with
  | none =>
    rw [answer] at result
    rw [result.1]
    simp
  | some bytes =>
    rw [answer] at result
    refine ⟨by simp [result.1],?_⟩
    intro xy accepted
    have scratch : after.readReg64 .x20 = call.readReg64 .x20 := by
      have same : after.readReg64 .x20 = point.readReg64 .x20 := rfl
      exact same.trans (serial.preserved ⟨3, by decide⟩)
    have dst : call.readReg64 .x1 = after.readReg64 .x20 + 376 := by
      rw [scratch]
      simp (config := {decide := true}) [call, decompressEntry, requiredKeysGate, Reg.x0, Reg.x1, Reg.x20, Reg.lr]
    change (rawInput point.mem (after.readReg64 .x20 + 376) 64).data.toList = xy
    rw [← dst]
    exact (pointOutputRaw call point bytes result.2).trans (Option.some.inj accepted)

end Discv5.ENRDecode.ARM64
