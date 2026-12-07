import Reference.Discv5NodeFind

namespace Discv5.NodeFind

private theorem earliest (slots : Nat → Slot) (query : Nat → BitVec 8) (start count i : Nat) :
    search slots query start count = some i ↔
      start ≤ i ∧ i < start + count ∧ qualifies query (slots i) = true ∧
      ∀ j, start ≤ j → j < i → qualifies query (slots j) = false := by
  induction count generalizing start with
  | zero => simp [search]; omega
  | succ count ih =>
    by_cases current : qualifies query (slots start) = true
    · simp only [search, if_pos current, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _, by omega, current, fun j hj hk => False.elim (by omega)⟩
      · rintro ⟨lower, _, _, earlier⟩
        by_cases same : start = i
        · exact same
        · exact Bool.noConfusion ((earlier start (Nat.le_refl _) (by omega)).symm.trans current)
    · rw [search, if_neg current, ih]
      constructor
      · rintro ⟨lower, upper, found, earlier⟩
        refine ⟨by omega, by omega, found, fun j hj hk => ?_⟩
        by_cases same : j = start
        · exact same.symm ▸ Bool.eq_false_iff.mpr current
        · exact earlier j (by omega) hk
      · rintro ⟨lower, upper, found, earlier⟩
        have distinct : start ≠ i := fun same => current (same.symm ▸ found)
        exact ⟨by omega, by omega, found, fun j hj hk => earlier j (by omega) hk⟩

theorem qualifies_iff (slot : Slot) (needle : Nat → BitVec 8) :
    qualifies needle slot = true ↔
      slot.marker ≠ 0 ∧ ∀ j < identifierSize, slot.identifier j = needle j := by
  unfold qualifies
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  change _ ∧ Discv5.Reference.byteEqual slot.identifier needle identifierSize = 1 ↔ _
  rw [Discv5.Reference.byteEqual_eq_one_iff]

/-- Among occupied member and replacement slots, the first matching node
identifier in table order is returned. Duplicate identifiers preserve order. -/
theorem reference_is_first (slots : Nat → Slot) (needle : Nat → BitVec 8) (i : Nat) :
    reference slots needle = some i ↔ i < slotCount ∧
      (slots i).marker ≠ 0 ∧ (∀ j < identifierSize, (slots i).identifier j = needle j) ∧
      ∀ k < i, (slots k).marker = 0 ∨ ∃ j < identifierSize, (slots k).identifier j ≠ needle j := by
  unfold reference
  rw [earliest]
  have rejection (k : Nat) : qualifies needle (slots k) = false ↔
      (slots k).marker = 0 ∨ ∃ j < identifierSize, (slots k).identifier j ≠ needle j := by
    rw [Bool.eq_false_iff]
    change (¬ qualifies needle (slots k) = true) ↔ _
    rw [qualifies_iff]
    by_cases free : (slots k).marker = 0#8 <;> simp [free]
  simp only [Nat.zero_le, Nat.zero_add, true_and, qualifies_iff, rejection]
  constructor
  · rintro ⟨inTable, ⟨occupied, equal⟩, earlier⟩
    exact ⟨inTable, occupied, equal, fun k ki => earlier k trivial ki⟩
  · rintro ⟨inTable, occupied, equal, earlier⟩
    exact ⟨inTable, ⟨occupied, equal⟩, fun k _ ki => earlier k ki⟩

end Discv5.NodeFind
