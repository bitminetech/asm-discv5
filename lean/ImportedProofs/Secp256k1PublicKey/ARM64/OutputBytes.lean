import Proofs.ModularAdd.ARMMemory
import Proofs.HMACSHA256.ARM64Memory
import Mathlib.Tactic.IntervalCases

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (rev64 Memory)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open EthLib.Base.ByteOrder (toLE)

abbrev Word := BitVec 64

-- These word-packing and memory-byte lemmas are adapted from the pinned
-- provider's KzgFrToBytes.Bytes and KzgDomain.ARMValue without importing
-- the unrelated KZG routines.
def reverseWords (w : Words) : Words := ⟨rev64 w.high, rev64 w.midHigh, rev64 w.midLow, rev64 w.low⟩

private def packed (w : Words) : BitVec 256 := w.high ++ w.midHigh ++ w.midLow ++ w.low

private theorem packed_value (w : Words) : (packed w).toNat = w.value := by
  simp only [packed, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt w.low.isLt, ← Nat.shiftLeft_add_eq_or_of_lt w.midLow.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt w.midHigh.isLt]
  simp only [Words.value, Nat.shiftLeft_eq, Crypto.P256.ModAdd.B, Nat.reducePow]
  omega

private theorem byte_at (w : Words) (i : Nat) (fit : i < 32) :
    (toLE 32 w.value)[i] = UInt8.ofBitVec ((packed w).extractLsb' (8 * i) 8) := by
  apply UInt8.toNat_inj.mp
  simp only [toLE, Vector.getElem_ofFn, UInt8.toNat_ofBitVec, ← packed_value]
  rfl

set_option maxHeartbeats 12000000 in
private theorem reverse_packed_byte (w : Words) (i : Nat) (fit : i < 32) :
    (packed (reverseWords w)).extractLsb' (8 * i) 8 = (packed w).extractLsb' (8 * (31 - i)) 8 := by
  interval_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro k bit
  all_goals interval_cases k
  all_goals
    simp only [packed, reverseWords, Arm64.rev64]
    repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]
    rfl

theorem encode_reversed (w : Words) : toLE 32 (reverseWords w).value = (toLE 32 w.value).reverse := by
  apply Vector.ext
  intro i fit
  rw [Vector.getElem_reverse, byte_at, byte_at, reverse_packed_byte w i fit]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem packed_octet (w : Words) (limb item : Nat) (wordFits : limb < 4) (byteFits : item < 8) :
    (packed w).extractLsb' (8 * (8 * limb + item)) 8 =
      (Crypto.P256.ModAdd.ARM64.wordAt w limb).extractLsb' (8 * item) 8 := by
  interval_cases limb <;> interval_cases item <;> apply BitVec.eq_of_getLsbD_eq <;> intro k bit
  all_goals interval_cases k
  all_goals
    simp only [packed, Crypto.P256.ModAdd.ARM64.wordAt]
    repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]
    rfl

private theorem limb_address (m : Memory) (base : Word) (j : Nat) (fits : j < 4) :
    Crypto.P256.ModAdd.ARM64.wordAt (readLimbs m base) j = m.read64 (base + BitVec.ofNat 64 (8 * j)) := by
  interval_cases j <;> simp [Crypto.P256.ModAdd.ARM64.wordAt, readLimbs]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem memory_byte (m : Memory) (base : Word) (j : Fin 32) :
    UInt8.ofBitVec (m.read8 (base + BitVec.ofNat 64 j.val)) = (toLE 32 (readLimbs m base).value)[j.val] := by
  have encoded : (toLE 32 (readLimbs m base).value)[j.val] =
      UInt8.ofBitVec ((packed (readLimbs m base)).extractLsb' (8 * j.val) 8) := by
    apply UInt8.toNat_inj.mp
    simp only [toLE, Vector.getElem_ofFn, UInt8.toNat_ofBitVec, ← packed_value]
    rfl
  rw [encoded]
  have limb : j.val / 8 < 4 := by have := j.isLt; omega
  have item : j.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have index : 8 * (j.val / 8) + j.val % 8 = j.val := by omega
  have out := packed_octet (readLimbs m base) (j.val / 8) (j.val % 8) limb item
  rw [index, limb_address m base _ limb, read64_byte m _ ⟨_, item⟩, BitVec.add_assoc, ← BitVec.ofNat_add, index] at out
  exact congrArg UInt8.ofBitVec out.symm

end Discv5.Imported.Secp256k1PublicKey.ARM64
