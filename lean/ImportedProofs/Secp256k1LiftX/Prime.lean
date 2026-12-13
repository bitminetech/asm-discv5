import ImportedProofs.Secp256k1LiftX.Reference
import EthLib.Cryptography.Proofs.Pratt
import Mathlib.Tactic.NormNum.Prime

namespace Discv5.Imported.Secp256k1LiftX

open EthLib.Cryptography

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

/- The factorizations and witnesses are Lucas certificates. Each factorization and modular
power is checked by the kernel at the concrete value. -/
private theorem prime_173378833005251801 : Nat.Prime 173378833005251801 :=
  Pratt.prime_of_lucas 173378833005251801 6
    [(2, 3), (5, 2), (2621, 1), (24809, 1), (13331831, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_22149492674086928081353 : Nat.Prime 22149492674086928081353 :=
  Pratt.prime_of_lucas 22149492674086928081353 5
    [(2, 3), (3, 1), (5323, 1), (173378833005251801, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        first
        | exact prime_173378833005251801
        | norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_132896956044521568488119 : Nat.Prime 132896956044521568488119 :=
  Pratt.prime_of_lucas 132896956044521568488119 6
    [(2, 1), (3, 1), (22149492674086928081353, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;>
        first
        | exact prime_22149492674086928081353
        | norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_107590001 : Nat.Prime 107590001 :=
  Pratt.prime_of_lucas 107590001 3
    [(2, 4), (5, 4), (7, 1), (29, 1), (53, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_255515944373312847190720520512484175977 : Nat.Prime 255515944373312847190720520512484175977 :=
  Pratt.prime_of_lucas 255515944373312847190720520512484175977 3
    [(2, 3), (7, 2), (11, 1), (1627, 1), (2657, 1), (4423, 1), (96557, 1), (41201, 1), (107590001, 1), (7240687, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_107590001
        | norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_205115282021455665897114700593932402728804164701536103180137503955397371 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 :=
  Pratt.prime_of_lucas 205115282021455665897114700593932402728804164701536103180137503955397371 10
    [(2, 1), (3, 1), (5, 1), (29, 2), (31, 1), (7723, 1), (132896956044521568488119, 1), (255515944373312847190720520512484175977, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_132896956044521568488119
        | exact prime_255515944373312847190720520512484175977
        | norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_is_prime : Nat.Prime prime :=
  Pratt.prime_of_lucas prime 3
    [(2, 1), (3, 1), (7, 1), (13441, 1), (205115282021455665897114700593932402728804164701536103180137503955397371, 1)]
    (by decide +kernel)
    (by
      intro factor member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact prime_205115282021455665897114700593932402728804164701536103180137503955397371
        | norm_num)
    (by decide +kernel) (by decide +kernel)

end Discv5.Imported.Secp256k1LiftX
