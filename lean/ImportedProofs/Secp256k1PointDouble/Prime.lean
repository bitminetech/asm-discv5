import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace Discv5.Imported.Secp256k1PointDouble

def prime : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f

/-- Modular exponentiation with a bound on the number of exponent bits. -/
private def binaryPower (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    let h := binaryPower p a fuel (e / 2)
    (h * h * (if e % 2 = 0 then 1 else a)) % p

private theorem binaryPower_cast (p a fuel e : Nat) (fits : e < 2 ^ fuel) :
    (binaryPower p a fuel e : ZMod p) = (a : ZMod p) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have zero : e = 0 := by simpa using fits
    simp [binaryPower, zero]
  | succ fuel ih =>
    rw [pow_succ] at fits
    have small : e / 2 < 2 ^ fuel := by omega
    simp only [binaryPower, ZMod.natCast_mod, Nat.cast_mul, ih _ small]
    have split : e = e / 2 + e / 2 + e % 2 := by omega
    have h : (a : ZMod p) ^ e = (a : ZMod p) ^ (e / 2) * (a : ZMod p) ^ (e / 2) *
        (a : ZMod p) ^ (e % 2) := by
      conv_lhs => rw [split]
      rw [pow_add, pow_add]
    rw [h]
    by_cases he : e % 2 = 0
    · simp [he]
    · have one : e % 2 = 1 := by omega
      simp [one]

private theorem prime_factor_mem {q : Nat} (hq : q.Prime) (factors : List Nat)
    (primeFactors : ∀ x ∈ factors, Nat.Prime x) (divides : q ∣ factors.prod) :
    q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one divides).elim
  | cons p rest ih =>
    rw [List.prod_cons] at divides
    rcases (Nat.Prime.dvd_mul hq).mp divides with hp | hr
    · rw [(Nat.prime_dvd_prime_iff_eq hq (primeFactors p (by simp))).mp hp]
      simp
    · exact List.mem_cons_of_mem _ (ih (fun x hx => primeFactors x (List.mem_cons_of_mem _ hx)) hr)

set_option maxRecDepth 10000 in
private theorem certify (p witness : Nat) (factors : List Nat)
    (lower : 1 < p) (upper : p ≤ 2 ^ 256)
    (factorization : p - 1 = factors.prod)
    (primeFactors : ∀ q ∈ factors, Nat.Prime q)
    (identity : binaryPower p witness 256 (p - 1) = 1)
    (primitive : factors.all (fun q => binaryPower p witness 256 ((p - 1) / q) % p != 1) = true) :
    Nat.Prime p := by
  have fits : p - 1 < 2 ^ 256 := by omega
  refine lucas_primality p (witness : ZMod p) ?_ ?_
  · rw [← binaryPower_cast _ _ _ _ fits, identity, Nat.cast_one]
  · intro q hq hd eq
    have member := prime_factor_mem hq factors primeFactors (factorization ▸ hd)
    have rejected := List.all_eq_true.mp primitive q member
    have bounded : (p - 1) / q < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits
    rw [← binaryPower_cast _ _ _ _ bounded] at eq
    have residue : binaryPower p witness 256 ((p - 1) / q) % p = 1 := by
      have value := congrArg ZMod.val eq
      simpa [ZMod.val_natCast, ZMod.val_one'' (Nat.ne_of_gt lower)] using value
    simp [residue] at rejected

/- The certificate witnesses and factorizations are published in
`KeyAIGit/ecdlp-lean-verification/Ecdlp/Proved/Secp256k1PrimeP.lean`. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_13331831 : Nat.Prime 13331831 := by
  refine certify 13331831 13 [2, 5, 971, 1373] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_173378833005251801 : Nat.Prime 173378833005251801 := by
  refine certify 173378833005251801 6 [2, 2, 2, 5, 5, 2621, 24809, 13331831] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_13331831
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_22149492674086928081353 : Nat.Prime 22149492674086928081353 := by
  refine certify 22149492674086928081353 5 [2, 2, 2, 3, 5323, 173378833005251801] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_173378833005251801
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_132896956044521568488119 : Nat.Prime 132896956044521568488119 := by
  refine certify 132896956044521568488119 6 [2, 3, 22149492674086928081353] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_22149492674086928081353
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_107590001 : Nat.Prime 107590001 := by
  refine certify 107590001 3 [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_1206781 : Nat.Prime 1206781 := by
  refine certify 1206781 10 [2, 2, 3, 5, 20113] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_7240687 : Nat.Prime 7240687 := by
  refine certify 7240687 3 [2, 3, 1206781] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1206781
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_255515944373312847190720520512484175977 : Nat.Prime 255515944373312847190720520512484175977 := by
  refine certify 255515944373312847190720520512484175977 3 [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 96557, 41201, 107590001, 7240687] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_107590001
  · exact prime_7240687
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prime_205115282021455665897114700593932402728804164701536103180137503955397371 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  refine certify 205115282021455665897114700593932402728804164701536103180137503955397371 10 [2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_132896956044521568488119
  · exact prime_255515944373312847190720520512484175977
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem prime_is_prime : Nat.Prime prime := by
  refine certify prime 3 [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_205115282021455665897114700593932402728804164701536103180137503955397371

end Discv5.Imported.Secp256k1PointDouble
