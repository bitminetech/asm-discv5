import EthLib.Base.ByteOrder
import Std

namespace Discv5.OnAddNode

open EthLib.Base.ByteOrder

def digits (width value : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (value >>> (8 * (width - 1 - i)))

theorem digits_succ (n x : Nat) :
    digits (n+1) x = digits n (x / 256) ++ [UInt8.ofNat x] := by
  unfold digits
  rw [List.range_succ, List.map_append]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero, List.map_cons,
    List.map_nil]
  congr 1
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    show 8*(n-i) = 8 + 8*(n-1-i) by omega, Nat.pow_add]

theorem ofBE_snoc (xs : List UInt8) (v : UInt8) :
    ofBE (xs ++ [v]) = 256 * ofBE xs + v.toNat := by
  rw [ofBE_eq_foldl, List.foldl_append, ofBE_eq_foldl]
  rfl

theorem ofBE_digits {n x : Nat} (bound : x < 256 ^ n) : ofBE (digits n x) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using bound
    subst x
    rfl
  | succ n ih =>
    rw [digits_succ, ofBE_snoc, ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      (by simpa only [Nat.pow_succ] using bound)), UInt8.toNat_ofNat']
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div x 256)

private theorem digits_rev (xs : List UInt8) :
    digits xs.reverse.length (ofBE xs.reverse) = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.reverse_cons, List.length_append, List.length_singleton, digits_succ, ofBE_snoc,
      Nat.mul_add_div (by decide : 256 > 0), Nat.div_eq_of_lt v.toNat_lt, Nat.add_zero, ih]
    have eq : UInt8.ofNat (256 * ofBE vs.reverse + v.toNat) = v := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      change _ % 256 = _
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt v.toNat_lt]
    rw [eq]

theorem digits_ofBE (xs : List UInt8) : digits xs.length (ofBE xs) = xs := by
  simpa only [List.reverse_reverse] using digits_rev xs.reverse

theorem word_byte (xs : List UInt8) (size : xs.length = 32) (i : Nat) (fit : i < 32) :
    (BitVec.ofNat 256 (ofBE xs)).extractLsb' (8*(31-i)) 8 = xs[i]!.toBitVec := by
  have h := digits_ofBE xs
  rw [size] at h
  have b := congrArg (fun ys => ys[i]!) h
  change (digits 32 (ofBE xs))[i]! = xs[i]! at b
  rw [getElem!_pos _ _ (by simpa [digits] using fit)] at b
  simp only [digits, List.getElem_map, List.getElem_range] at b
  have bounded : ofBE xs < 2^256 := by
    have hb := ofBE_lt xs
    rw [size] at hb
    exact hb
  rw [← b, UInt8.toBitVec_ofNat']
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

end Discv5.OnAddNode
