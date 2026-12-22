import ImportedProofs.Discv5ENRDecode.ARM64ExpandPoint
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationReturn
import ImportedProofs.Discv5ENRDecode.Reference

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Copy.ARM64 (readBytes readBytes_length)
open Expand (SerialResult)
open Discv5.Hash.ARM64 (rawInput)
open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Keccak (keccak256)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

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
