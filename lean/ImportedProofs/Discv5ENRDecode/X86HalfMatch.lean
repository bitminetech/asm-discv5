import ImportedProofs.Discv5ENRDecode.X86IdentityFlag

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)
open Portable (wireRowBytes)

def littlePair (x y : BitVec 8) : Val :=
  (y.setWidth 64 <<< 8) ||| x.setWidth 64

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem half_injective (a b c d : BitVec 8)
    (eq : (littlePair a b).setWidth 16 = (littlePair c d).setWidth 16) : a = c ∧ b = d := by
  unfold littlePair at eq
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have test := congrArg (fun x : BitVec 16 => x.getLsbD i) eq
    have small : i < 16 := by omega
    simp [hi, small] at test
    exact test
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have test := congrArg (fun x : BitVec 16 => x.getLsbD (i+8)) eq
    have high : 8 ≤ i + 8 := by omega
    have small : i+8 < 16 := by omega
    simp [high, small] at test
    exact test

theorem half_low (x : Val) :
    (Value.trunc .w (halfValue x)).setWidth 16 = x.setWidth 16 := by
  simp only [halfValue, Value.zext, Value.trunc, BitVec.setWidth_and]
  change ((x.setWidth 16 &&& BitVec.allOnes 16) &&& BitVec.allOnes 16) &&& BitVec.allOnes 16 = _
  rw [BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_allOnes]

theorem matched_half (wire : ByteArray) (start j : Nat) (inside : j + 2 ≤ keyTable.length) :
    matchesName .w (halfValue (wireHalf wire start)) j = true ↔
      wire.data[start]! = keyTable[j]! ∧ wire.data[start+1]! = keyTable[j+1]! := by
  have names : nameWord j .w = littlePair keyTable[j]!.toBitVec keyTable[j+1]!.toBitVec := by
    change nameBits j 2 = _
    simp [nameBits, littlePair]
  simp only [matchesName, Value.isZero, Flags.subResult, beq_iff_eq, names]
  constructor
  · intro zero
    have low := congrArg (BitVec.setWidth 16) zero
    rw [Value.trunc, Value.trunc, BitVec.setWidth_and, BitVec.setWidth_and] at low
    change ((_ : Val).setWidth 16 &&& BitVec.allOnes 16) &&& BitVec.allOnes 16 = 0#16 at low
    rw [BitVec.and_allOnes, BitVec.and_allOnes] at low
    have same (x y : Val) (h : (x - y).setWidth 16 = 0#16) : x.setWidth 16 = y.setWidth 16 := by
      bv_omega
    have equal := same _ _ low
    rw [half_low] at equal
    obtain ⟨a,b⟩ := half_injective wire.data[start]!.toBitVec wire.data[start+1]!.toBitVec _ _ equal
    exact ⟨UInt8.toBitVec_inj.mp a, UInt8.toBitVec_inj.mp b⟩
  · rintro ⟨a,b⟩
    rw [wireHalf, a, b]
    have namesBound : j ≤ 31 := by change j + 2 ≤ 33 at inside; omega
    have cases : ∀ i : Fin 32,
        let v := littlePair keyTable[i.val]!.toBitVec keyTable[i.val+1]!.toBitVec
        Value.trunc .w (Value.trunc .w (Value.trunc .w (halfValue v) - v)) = 0 := by decide +kernel
    exact cases ⟨j, by omega⟩

end Discv5.ENRDecode.X86_64
