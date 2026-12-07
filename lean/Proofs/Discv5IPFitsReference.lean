import Reference.Discv5IPFits
import Init.Omega

namespace Discv5.IPFits

theorem countSlot_bounds (policy : Policy) (candidate : Endpoint) (bucket excluded : Word)
    (counts : Counts) (slot : Slot) (h : counts.2 ≤ counts.1) :
    let next := countSlot policy candidate bucket excluded counts slot
    next.1 ≤ counts.1 + 1 ∧ next.2 ≤ next.1 := by
  by_cases matched : slotMatches policy candidate excluded slot = true
  · by_cases inBucket : (slot.bucket.zeroExtend 64 == bucket) = true
    · simp [countSlot, matched, inBucket, h]
    · simp [countSlot, matched, inBucket]
      omega
  · simp [countSlot, matched, h]

theorem foldl_bounds (policy : Policy) (candidate : Endpoint) (bucket excluded : Word)
    (slots : List Slot) (counts : Counts) (h : counts.2 ≤ counts.1) :
    let final := slots.foldl (countSlot policy candidate bucket excluded) counts
    final.1 ≤ counts.1 + slots.length ∧ final.2 ≤ final.1 := by
  induction slots generalizing counts with
  | nil => simp [h]
  | cons slot slots ih =>
    let next := countSlot policy candidate bucket excluded counts slot
    have step := countSlot_bounds policy candidate bucket excluded counts slot h
    obtain ⟨most, ordered⟩ := ih next step.2
    change (slots.foldl _ next).1 ≤ counts.1 + (slot :: slots).length ∧
      (slots.foldl _ next).2 ≤ (slots.foldl _ next).1
    refine ⟨?_, ordered⟩
    have increment : next.1 ≤ counts.1 + 1 := step.1
    simp only [List.length_cons]
    omega

theorem prefixBytes_within (bits : Nat) (within : bits ≤ 128) :
    Discv5.Reference.prefixBytes bits ≤ 16 := by
  unfold Discv5.Reference.prefixBytes
  by_cases whole : bits % 8 = 0
  · simp [whole]
    omega
  · simp [whole]
    omega

theorem prefix_agrees (left right otherLeft otherRight : Nat → BitVec 8) (bits : Nat)
    (leftEq : ∀ i < Discv5.Reference.prefixBytes bits, left i = otherLeft i)
    (rightEq : ∀ i < Discv5.Reference.prefixBytes bits, right i = otherRight i) :
    Discv5.Reference.prefixEqual left right bits =
      Discv5.Reference.prefixEqual otherLeft otherRight bits := by
  have same : Discv5.Reference.prefixEqual left right bits = 1 ↔
      Discv5.Reference.prefixEqual otherLeft otherRight bits = 1 := by
    rw [Discv5.Reference.prefixEqual_eq_one_iff, Discv5.Reference.prefixEqual_eq_one_iff]
    have full : ∀ i < bits / 8, left i = otherLeft i ∧ right i = otherRight i := by
      intro i hi
      have bound : i < Discv5.Reference.prefixBytes bits := by
        unfold Discv5.Reference.prefixBytes
        omega
      exact ⟨leftEq i bound, rightEq i bound⟩
    have suffix : bits % 8 = 0 ∨
        left (bits / 8) = otherLeft (bits / 8) ∧ right (bits / 8) = otherRight (bits / 8) := by
      by_cases whole : bits % 8 = 0
      · exact Or.inl whole
      · have bound : bits / 8 < Discv5.Reference.prefixBytes bits := by
          simp [Discv5.Reference.prefixBytes, whole]
        exact Or.inr ⟨leftEq _ bound, rightEq _ bound⟩
    constructor <;> intro h
    · refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨a, b⟩ := full i hi
        exact a.symm.trans ((h.1 i hi).trans b)
      · rcases suffix with whole | ⟨a, b⟩
        · exact Or.inl whole
        · simpa only [a, b] using h.2
    · refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨a, b⟩ := full i hi
        exact a.trans ((h.1 i hi).trans b.symm)
      · rcases suffix with whole | ⟨a, b⟩
        · exact Or.inl whole
        · simpa only [a, b] using h.2
  have values (a b : Nat → BitVec 8) :
      Discv5.Reference.prefixEqual a b bits = 0 ∨
        Discv5.Reference.prefixEqual a b bits = 1 := by
    unfold Discv5.Reference.prefixEqual
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases values left right with zero | one
  · rcases values otherLeft otherRight with zero' | one'
    · exact zero.trans zero'.symm
    · exact False.elim ((by decide : (0 : Word) ≠ 1) (zero.symm.trans (same.mpr one')))
  · exact one.trans (same.mp one).symm

end Discv5.IPFits
