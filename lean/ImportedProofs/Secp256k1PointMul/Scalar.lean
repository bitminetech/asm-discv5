import ImportedProofs.Secp256k1PointMul.Reference

namespace Discv5.Imported.Secp256k1PointMul

/-- Each hardware loop reads one of four little-endian limbs according to a
public bit index, then shifts it by the low six bits of that same index. -/
def scalarLimb (scalar index : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (scalar / 2 ^ (64 * index))

theorem loaded_scalar_bit (scalar : Nat) (counter : Fin 256) :
    (scalarLimb scalar (counter.val / 64)).getLsbD (counter.val % 64) =
      scalar.testBit counter.val := by
  have within : counter.val % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold scalarLimb BitVec.getLsbD
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [within, Nat.mod_add_div counter.val 64]

theorem scalar_limb_fits (counter : Fin 256) : 8 * (counter.val / 64) + 8 ≤ 32 := by
  have := counter.isLt
  omega

theorem scalar_prefix_step (scalar remaining : Nat) :
    2 * (scalar / 2 ^ (remaining + 1)) + (scalar.testBit remaining).toNat =
      scalar / 2 ^ remaining := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  generalize scalar / 2 ^ remaining = value
  by_cases h : value % 2 = 1 <;> simp [h] <;> omega

theorem scalar_prefix_initial (scalar : BitVec 256) : scalar.toNat / 2 ^ 256 = 0 :=
  Nat.div_eq_of_lt scalar.isLt

theorem scalar_prefix_final (scalar : BitVec 256) : scalar.toNat / 2 ^ 0 = scalar.toNat := by
  simp

end Discv5.Imported.Secp256k1PointMul
