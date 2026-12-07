import Reference.Discv5StoreBE
import Init.Data.BitVec.Lemmas
import Init.Omega

namespace Discv5.StoreBE

/-- Scalar instruction invariant at a loop head with `remaining` bytes to write. -/
def bitCount (remaining : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (remaining * 8)

theorem initial_count (n : BitVec 64) : n <<< 3 = bitCount n.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [bitCount, Nat.shiftLeft_eq, Nat.mul_comm]

theorem decrement_count (remaining : Nat) :
    bitCount (remaining + 1) - 8 = bitCount remaining := by
  simp only [bitCount, Nat.add_mul, Nat.one_mul, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem count_zero_iff (remaining : Nat) (bound : remaining ≤ 8) :
    bitCount remaining = 0 ↔ remaining = 0 := by
  have range : remaining * 8 < 2 ^ 64 := by omega
  simp [bitCount, BitVec.toNat_eq, Nat.mod_eq_of_lt range]
  omega

/-- All three ISA shift counts preserve the same byte for a nonzero iteration.
The x86 CL mask and the ARM64/RV64 register shift masks reduce to modulo 64. -/
theorem shifted_byte (value : BitVec 64) (remaining : Nat) (bound : remaining < 8) :
    (value >>> ((bitCount remaining).toNat % 64)).truncate 8 = byteAt value remaining := by
  have range : remaining * 8 < 64 := by omega
  have wordRange : remaining * 8 < 2 ^ 64 := by omega
  simp only [bitCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wordRange, Nat.mod_eq_of_lt range,
    byteAt, BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_comm remaining 8, Nat.pow_mul]

end Discv5.StoreBE
