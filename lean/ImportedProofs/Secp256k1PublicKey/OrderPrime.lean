import ImportedProofs.Secp256k1PublicKey.Reference
import EthLib.Cryptography.Proofs.Pratt
import Mathlib.Tactic.NormNum.Prime

namespace Discv5.Imported.Secp256k1PublicKey

open EthLib.Cryptography

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/- These Lucas certificates are checked using the pinned EthLib Pratt theorem.
The witness, factorization and modular-power checks use kernel reduction. -/

private theorem prime_4681609 : Nat.Prime 4681609 :=
  Pratt.prime_of_lucas 4681609 23
    [(2, 3), (3, 1), (97, 1), (2011, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_107361793816595537 : Nat.Prime 107361793816595537 :=
  Pratt.prime_of_lucas 107361793816595537 3
    [(2, 4), (16699, 1), (85831, 1), (4681609, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_4681609)
    (by decide +kernel) (by decide +kernel)

private theorem prime_44706919 : Nat.Prime 44706919 :=
  Pratt.prime_of_lucas 44706919 6
    [(2, 1), (3, 1), (797, 1), (9349, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 :=
  Pratt.prime_of_lucas 174723607534414371449 3
    [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1), (44706919, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_44706919)
    (by decide +kernel) (by decide +kernel)

private theorem prime_545358713 : Nat.Prime 545358713 :=
  Pratt.prime_of_lucas 545358713 5
    [(2, 3), (41, 1), (59, 1), (28181, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1627771 : Nat.Prime 1627771 :=
  Pratt.prime_of_lucas 1627771 3
    [(2, 1), (3, 1), (5, 1), (29, 1), (1871, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_297159362677 : Nat.Prime 297159362677 :=
  Pratt.prime_of_lucas 297159362677 2
    [(2, 2), (3, 2), (11, 1), (461, 1), (1627771, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_1627771)
    (by decide +kernel) (by decide +kernel)

private theorem prime_29047611873442575647497758179 : Nat.Prime 29047611873442575647497758179 :=
  Pratt.prime_of_lucas 29047611873442575647497758179 2
    [(2, 1), (293, 1), (305873, 1), (545358713, 1), (297159362677, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_545358713
      · exact prime_297159362677)
    (by decide +kernel) (by decide +kernel)

private theorem prime_341948486974166000522343609283189 : Nat.Prime 341948486974166000522343609283189 :=
  Pratt.prime_of_lucas 341948486974166000522343609283189 2
    [(2, 2), (3, 3), (109, 1), (29047611873442575647497758179, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_29047611873442575647497758179)
    (by decide +kernel) (by decide +kernel)

theorem order_prime : Nat.Prime order :=
  Pratt.prime_of_lucas order 7
    [(2, 6), (3, 1), (149, 1), (631, 1), (107361793816595537, 1), (174723607534414371449, 1), (341948486974166000522343609283189, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_107361793816595537
      · exact prime_174723607534414371449
      · exact prime_341948486974166000522343609283189)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem generator_order_multiple :
    Secp256k1PointMul.scalarMul (Secp256k1PointAdd.affine generator) order = none := by
  decide +kernel

end Discv5.Imported.Secp256k1PublicKey
