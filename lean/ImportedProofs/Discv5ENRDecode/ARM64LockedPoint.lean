import ImportedProofs.Discv5ENRDecode.ARM64LockedRequiredFields
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationReturn
import ImportedProofs.Discv5ENRDecode.Reference

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Copy.ARM64 (readBytes readBytes_length)
open Discv5.Imported.Secp256k1Decompress.ARM64 (inputTag inputX output outputAt SerialResult)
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
    Discv5.Imported.Secp256k1Decompress.reference (inputTag call) (inputX call) =
      decompressKey key.data.toList := by
  let call := decompressEntry base target (requiredKeysGate base s)
  have ptr : call.readReg64 .x0 = s.readReg64 .x21 + 32#64 := by
    simp (config := {decide := true}) [call, decompressEntry, requiredKeysGate, Reg.x0, Reg.x1, Reg.lr]
  have mem : call.mem = s.mem.write64 (s.readReg64 .x21 + 128#64) (s.readReg64 .x27) := rfl
  have keyBytes : (readBytes call.mem (call.readReg64 .x0) 33).map UInt8.ofBitVec = key.data.toList := by
    rw [ptr]
    change publishedKeyBytes call.mem (s.readReg64 .x21) = _
    rw [mem, publishedKeyBytes_write64 (off := 128) _ (by decide) (by decide)]
    exact published
  have tag : inputTag call = (key.data.toList.headD 0).toNat := by
    rw [← keyBytes]
    rfl
  have x : inputX call = Discv5.Imported.Secp256k1Decompress.readCoordinate key.data.toList.tail := by
    rw [← keyBytes, inputX, nativeOctets]
    rfl
  change Discv5.Imported.Secp256k1Decompress.reference (inputTag call) (inputX call) =
    decompressKey key.data.toList
  rw [tag, x]
  rfl

private theorem pointOutputRaw (call point : State) :
    (rawInput point.mem (call.readReg64 .x1) 64).data.toList = outputAt call point := by
  unfold outputAt Discv5.Imported.Secp256k1Decompress.ARM64.coordinateAt output
  apply List.ext_getElem
  · simp [rawInput]
  · intro i h1 _
    simp only [rawInput, Array.getElem_toList, Vector.getElem_toArray, Vector.getElem_ofFn]
    by_cases first : i < 32
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using first), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt first),
        List.getElem_ofFn]
      simp only [List.length_ofFn, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_sub_of_le (Nat.le_of_not_gt first)]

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
  have referenceEq := decompressReadsPublishedKey (base := base) (target := target) published
  have status := serial.returnedStatus
  have result := serial.result
  dsimp only at referenceEq
  rw [referenceEq] at status result
  refine ⟨?_, ?_⟩
  · cases run : decompressKey key.data.toList <;> simp [run] at status ⊢
    · rw [status]
      decide
    · rw [status]
      rfl
  · intro xy accepted
    rw [accepted] at result
    have scratch : after.readReg64 .x20 = call.readReg64 .x20 := by
      have same : after.readReg64 .x20 = point.readReg64 .x20 := rfl
      exact same.trans (serial.preserved ⟨3, by decide⟩)
    have dst : call.readReg64 .x1 = after.readReg64 .x20 + 376 := by
      rw [scratch]
      simp (config := {decide := true}) [call, decompressEntry, requiredKeysGate, Reg.x0, Reg.x1, Reg.x20, Reg.lr]
    change (rawInput point.mem (after.readReg64 .x20 + 376) 64).data.toList = xy
    rw [← dst, pointOutputRaw]
    exact result

theorem lockedPointDigest {base target s point hashed}
    {calls : Discv5.Hash.ARM64.CallWords} {key : ByteArray} {xy : List UInt8}
    (published : publishedKeyBytes s.mem (s.readReg64 .x21) = key.data.toList)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (accepted : decompressKey key.data.toList = some xy)
    (hash : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) hashed) :
    memoryBytes32 hashed.mem (s.readReg64 .x21) = (keccak256 ⟨xy.toArray⟩).map UInt8.toBitVec := by
  have pointBytes := (decompressPointResult (base := base) (target := target) published serial).2 xy accepted
  have input : rawInput (decompressReturnGate base point).mem
      ((decompressReturnGate base point).readReg64 .x20 + 376) 64 = ⟨xy.toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [List.toList_toArray] using pointBytes
  have out : (decompressReturnGate base point).readReg64 .x21 = s.readReg64 .x21 := by
    have stable := serial.preserved ⟨4, by decide⟩
    exact stable
  have digest := pointDigest hash
  rwa [input, out] at digest

theorem ParserContinuation.invalidPoint {base target encoded table out stack off wire returned s point}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (auth : s.pc = base + 0x3c8) (wireBound : wire.size ≤ 300)
    (required : s.readReg64 .x28 = 3)
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (invalid : point.readReg64 .x0 ≠ 0) {capacity : Nat} (enough : 10240 ≤ capacity) :
    reference capacity wire = .invalidRecord := by
  obtain ⟨record, _, key, _, _, _, _, _, decoded, id, pointKey, size, bytes⟩ :=
    cont.requiredFields loan auth wireBound required
  obtain ⟨_, _, _, _, samePrefix⟩ := cont.authentication loan auth
  have read := (decompressPointResult (base := base) (target := target) (key := key)
    (by rwa [samePrefix.outReg]) serial).1.mp invalid
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough), decoded]
  change (match checkV4 record with
    | none => Outcome.invalidRecord | some value => Outcome.checked value) = .invalidRecord
  suffices rejected : checkV4 record = none by rw [rejected]
  unfold checkV4 checkV4Using
  split
  · rfl
  · simp only [id, ne_eq, not_true_eq_false, if_false, pointKey, size, bind, Option.bind]
    rw [read]

end Discv5.ENRDecode.ARM64
