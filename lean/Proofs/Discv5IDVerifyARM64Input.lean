import Proofs.Discv5IDVerifyARM64Copy
import ImportedProofs.Secp256k1Verify.ARM64.Baseline

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Discv5.Imported
open AES128GHASH.RV64 (octets)

private theorem octets_take (m : Memory) (p : BitVec 64) (n k : Nat) (fit : k ≤ n) :
    (octets m p n).take k = octets m p k := by
  apply List.ext_getElem
  · simp [octets, Nat.min_eq_left fit]
  · intro i hi hj
    simp [octets]

private theorem octets_drop (m : Memory) (p : BitVec 64) (n k : Nat) :
    (octets m p n).drop k = octets m (p + BitVec.ofNat 64 k) (n - k) := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi hj
    simp [octets, BitVec.ofNat_add, BitVec.add_assoc]

private theorem octets_head (m : Memory) (p : BitVec 64) (n : Nat) :
    ((octets m p (n + 1)).headD 0).toNat = (m.read8 p).toNat := by
  have head (xs : List UInt8) : xs.headD 0 = xs[0]?.getD 0 := by cases xs <;> rfl
  rw [head]
  simp [octets]

theorem verify_input_of_octets (s : State) :
    Secp256k1Verify.ARM64.entryInput s =
      Secp256k1Verify.inputOfBytes (octets s.mem (s.readReg64 .x0) 33)
        (octets s.mem (s.readReg64 .x1) 32) (octets s.mem (s.readReg64 .x2) 64) := by
  have key := octets_drop s.mem (s.readReg64 .x0) 33 1
  have r := octets_take s.mem (s.readReg64 .x2) 64 32 (by decide)
  have signatureS := octets_drop s.mem (s.readReg64 .x2) 64 32
  change (octets s.mem (s.readReg64 .x0) 33).drop 1 =
    octets s.mem (s.readReg64 .x0 + 1#64) 32 at key
  change (octets s.mem (s.readReg64 .x2) 64).drop 32 =
    octets s.mem (s.readReg64 .x2 + 32#64) 32 at signatureS
  have tail (xs : List UInt8) : xs.tail = xs.drop 1 := by cases xs <;> rfl
  simp only [Secp256k1Verify.ARM64.entryInput, Secp256k1Verify.inputOfBytes,
    Secp256k1Verify.ARM64.inputTag, Secp256k1Verify.ARM64.inputX,
    Secp256k1Verify.ARM64.inputHash, Secp256k1Verify.ARM64.inputR,
    Secp256k1Verify.ARM64.inputS, tail, key, r, signatureS]
  rw [show 33 = 32 + 1 from rfl, octets_head]

theorem linked_verify_input (input : Input) (s : State)
    (key : octets s.mem (s.readReg64 .x0) 33 = input.publicKey.toList)
    (hash : memoryBytes32 s.mem (s.readReg64 .x1) = input.digest.map UInt8.toBitVec)
    (signature : octets s.mem (s.readReg64 .x2) 64 = input.signature.data.toList) :
    Secp256k1Verify.reference (Secp256k1Verify.ARM64.entryInput s) = reference input := by
  rw [verify_input_of_octets, key, digest_octets hash, signature]
  exact linked_reference input

end Discv5.IDVerify.ARM64
