import Reference.Discv5LogDistance

namespace Discv5.LogDistance

theorem bitLength_bound {w : Nat} (value : BitVec w) (k : Nat) : bitLengthUpTo value k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [bitLengthUpTo]
    split <;> omega

theorem bitLength_zero_iff {w : Nat} (value : BitVec w) : bitLength value = 0 ↔ value = 0#w := by
  have absent (k : Nat) : bitLengthUpTo value k = 0 ↔ ∀ i < k, value.getLsbD i = false := by
    induction k with
    | zero => simp [bitLengthUpTo]
    | succ k ih =>
      rw [bitLengthUpTo]
      by_cases b : value.getLsbD k
      · simp only [b, if_true, Nat.succ_ne_zero, false_iff]
        intro h
        have no := h k (by omega)
        simp [b] at no
      · simp only [Bool.not_eq_true] at b
        simp only [b, Bool.false_eq_true, if_false, ih]
        constructor
        · intro h i small
          by_cases atTop : i = k
          · simpa [atTop] using b
          · exact h i (by omega)
        · intro h i small
          exact h i (by omega)
  rw [bitLength, absent]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using h i hi
  · rintro rfl i _
    simp

private theorem bitLength_low {w v : Nat} (hi : BitVec w) (lo : BitVec v) (k : Nat)
    (small : k ≤ v) : bitLengthUpTo (hi ++ lo) k = bitLengthUpTo lo k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitLengthUpTo, bitLengthUpTo, BitVec.getLsbD_append,
      if_pos (show k < v by omega), ih (by omega)]

private theorem bitLength_high {w v : Nat} (hi : BitVec w) (lo : BitVec v) (k : Nat) :
    bitLengthUpTo (hi ++ lo) (v + k) =
      if bitLengthUpTo hi k = 0 then bitLength lo else v + bitLengthUpTo hi k := by
  induction k with
  | zero => simp [bitLength, bitLength_low, bitLengthUpTo]
  | succ k ih =>
    rw [Nat.add_succ, bitLengthUpTo, bitLengthUpTo, BitVec.getLsbD_append,
      if_neg (show ¬ v + k < v by omega), show v + k - v = k by omega]
    by_cases b : hi.getLsbD k = true <;> simp [b, ih, Nat.add_assoc]

theorem bitLength_append {w v : Nat} (hi : BitVec w) (lo : BitVec v) :
    bitLength (hi ++ lo) = if hi = 0#w then bitLength lo else v + bitLength hi := by
  change bitLengthUpTo (hi ++ lo) (w + v) = _
  rw [congrArg (bitLengthUpTo (hi ++ lo)) (Nat.add_comm w v), bitLength_high]
  change (if bitLength hi = 0 then bitLength lo else v + bitLength hi) = _
  simp [bitLength_zero_iff]

end Discv5.LogDistance
