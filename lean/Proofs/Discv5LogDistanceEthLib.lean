import EthLib.Networking.Discv5.Distance
import Proofs.Discv5LogDistance

namespace Discv5.LogDistance

open EthLib.Base.ByteOrder

theorem bitLength_eq_log2 {w : Nat} (value : BitVec w) :
    bitLength value = if value.toNat = 0 then 0 else value.toNat.log2 + 1 := by
  by_cases zero : value.toNat = 0
  · have empty : value = 0#w := BitVec.eq_of_toNat_eq zero
    exact ((bitLength_zero_iff value).mpr empty).trans (if_pos zero).symm
  · rw [if_neg zero]
    have top : value.getLsbD value.toNat.log2 = true := Nat.testBit_log2 zero
    have scan (k : Nat) (fit : value.toNat.log2 + 1 ≤ k) :
        bitLengthUpTo value k = value.toNat.log2 + 1 := by
      induction k with
      | zero => omega
      | succ k prev =>
        rw [bitLengthUpTo]
        by_cases last : k = value.toNat.log2
        · simp only [last, top, if_true]
        · have cleared : value.getLsbD k = false :=
            Nat.testBit_lt_two_pow ((Nat.log2_lt zero).mp (by omega))
          simp only [cleared, Bool.false_eq_true, if_false]
          exact prev (by omega)
    exact scan w (Nat.succ_le_of_lt (BitVec.lt_of_getLsbD top))

private theorem read_toBE_go (n x : Nat) (written : List UInt8) (fit : x < 256 ^ n) :
    ofBE (toBE.go n x written) = 256 ^ written.length * x + ofBE written := by
  induction n generalizing x written with
  | zero =>
    have empty : x = 0 := by simpa using fit
    simp [toBE.go, empty]
  | succ n prev =>
    have quotient : x / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by simpa only [Nat.pow_succ] using fit)
    rw [toBE.go, prev _ _ quotient, List.length_cons]
    have octet : ofBE (UInt8.ofNat x :: written) = 256 ^ written.length * (x % 256) + ofBE written := by
      rw [ofBE_eq_foldl, List.foldl_cons, foldl_ofBE]
      simp
    rw [octet, Nat.pow_succ, Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add]
    rw [Nat.div_add_mod]

theorem toEthLibNodeId_value (value : NodeId) :
    ofBE (toEthLibNodeId value).toList = value.toNat := by
  change ofBE (toBE.go 32 value.toNat []) = value.toNat
  have fit : value.toNat < 256 ^ 32 := value.isLt
  simpa using read_toBE_go 32 value.toNat [] fit

theorem ethlib_distance (a b : NodeId) :
    EthLib.Networking.Discv5.distance (toEthLibNodeId a) (toEthLibNodeId b) = (a ^^^ b).toNat := by
  simp only [EthLib.Networking.Discv5.distance, toEthLibNodeId_value, BitVec.toNat_xor]

theorem reference_as_bits (a b : NodeId) : reference a b = bitLength (a ^^^ b) := by
  rw [reference, EthLib.Networking.Discv5.logDistance, ethlib_distance, bitLength_eq_log2]

theorem reference_le_256 (a b : NodeId) : reference a b ≤ 256 := by
  rw [reference_as_bits]
  exact bitLength_bound _ 256

end Discv5.LogDistance
