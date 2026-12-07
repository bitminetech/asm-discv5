import Reference.Discv5CandidateFind

namespace Discv5.Reference.CandidateFind

private theorem least_range (p : Nat → Bool) (start n i : Nat) :
    (List.range' start n).find? p = some i ↔
      start ≤ i ∧ i < start + n ∧ p i = true ∧ ∀ j, start ≤ j → j < i → p j = false := by
  induction n generalizing start with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range'_succ]
    by_cases current : p start = true
    · rw [List.find?_cons_of_pos current, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _, by omega, current, fun j hj hk => False.elim (by omega)⟩
      · rintro ⟨lower, _, _, earlier⟩
        by_cases same : start = i
        · exact same
        · exact Bool.noConfusion ((earlier start (Nat.le_refl _) (by omega)).symm.trans current)
    · rw [List.find?_cons_of_neg current, ih]
      constructor
      · rintro ⟨lower, upper, found, earlier⟩
        refine ⟨by omega, by omega, found, fun j hj hk => ?_⟩
        by_cases same : j = start
        · exact same.symm ▸ Bool.eq_false_iff.mpr current
        · exact earlier j (by omega) hk
      · rintro ⟨lower, upper, found, earlier⟩
        have different : start ≠ i := fun same => current (same.symm ▸ found)
        exact ⟨by omega, by omega, found, fun j hj hk => earlier j (by omega) hk⟩

/-- A duplicate match returns the least matching candidate index. -/
theorem find_is_first (query : Nat → BitVec 8) (ids : Nat → Nat → BitVec 8) (n i : Nat) :
    find query ids n = some i ↔
      i < n ∧ (∀ j < identifierSize, ids i j = query j) ∧
      ∀ k < i, ∃ j < identifierSize, ids k j ≠ query j := by
  have test (k : Nat) : idMatches query ids k = true ↔
      ∀ j < identifierSize, ids k j = query j := by
    unfold idMatches
    rw [beq_iff_eq]
    change Discv5.Reference.byteEqual (ids k) query identifierSize = 1 ↔ _
    exact Discv5.Reference.byteEqual_eq_one_iff _ _ _
  have noTest (k : Nat) : idMatches query ids k = false ↔
      ∃ j < identifierSize, ids k j ≠ query j := by
    rw [Bool.eq_false_iff]
    change (¬ idMatches query ids k = true) ↔ _
    rw [test]
    simp
  unfold find
  rw [show List.range n = List.range' 0 n from List.range_eq_range', least_range]
  simp only [Nat.zero_le, Nat.zero_add, true_and, test, noTest]
  constructor
  · rintro ⟨inside, matchAt, earlier⟩
    exact ⟨inside, matchAt, fun j hj => earlier j trivial hj⟩
  · rintro ⟨inside, matchAt, earlier⟩
    exact ⟨inside, matchAt, fun j _ hj => earlier j hj⟩

theorem find_none (query : Nat → BitVec 8) (ids : Nat → Nat → BitVec 8) (n : Nat) :
    find query ids n = none ↔ ∀ i < n, ∃ j < identifierSize, ids i j ≠ query j := by
  have misses (i : Nat) : ¬ idMatches query ids i = true ↔
      ∃ j < identifierSize, ids i j ≠ query j := by
    unfold idMatches
    rw [beq_iff_eq]
    change ¬ Discv5.Reference.byteEqual (ids i) query identifierSize = 1 ↔ _
    rw [Discv5.Reference.byteEqual_eq_one_iff]
    simp
  simp [find, List.find?_eq_none, List.mem_range, misses]

end Discv5.Reference.CandidateFind
