import ImportedProofs.Secp256k1Sign.InitKey
import ImportedProofs.Secp256k1Decompress.Reference

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1Decompress (coordinateBytes readCoordinate)
open Secp256k1LiftX (prime)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] Point.mul

private theorem read (k x : Nat) (small : x < 256 ^ k) :
    readCoordinate (toBytesBE k x) = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at small
    rw [show x = 0 by omega]
    rfl
  | succ k ih =>
    rw [pow_succ] at small
    have top := ih (x/256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr small)
    rw [toBytesBE,readCoordinate,List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold readCoordinate at top
    rw [top,UInt8.toNat_ofNat']
    omega

private theorem be (k n : Nat) :
    toBytesBE k n = (List.range k).map fun i => UInt8.ofNat (n >>> (8 * (k - 1 - i))) := by
  induction k generalizing n with
  | zero => simp [toBytesBE]
  | succ k ih =>
    rw [toBytesBE,ih,List.range_succ,List.map_append]
    congr 1
    · apply List.map_congr_left
      intro i h
      rw [List.mem_range] at h
      simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.succ_sub_one]
      rw [show k - i = k - 1 - i + 1 by omega, Nat.mul_add, Nat.mul_one,pow_add,mul_comm 256]
      rfl
    · simp
      exact UInt8.ofNat_mod_size

theorem coordinate (x : Fp) :
    readCoordinate x.toBytes = x.val ∧ coordinateBytes x.val = x.toBytes :=
  ⟨read 32 x.val (lt_of_lt_of_le x.isLt (by decide +kernel)),(be 32 x.val).symm⟩

theorem raw (x y : Fp) :
    (coordinates (.affine x y)).data.toList = coordinateBytes x.val ++ coordinateBytes y.val := by
  rw [(coordinate x).2,(coordinate y).2]
  simp only [coordinates,Point.encodeUncompressed,ByteArray.data_extract,
    Array.toList_extract,List.toList_toArray,List.cons_append]
  have length : (x.toBytes ++ y.toBytes).length ≤ 64 := by simp [Fp.length_toBytes]
  simp [List.extract,List.take_of_length_le length]

end Discv5.Init
