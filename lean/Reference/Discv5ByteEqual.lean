import Init

namespace Discv5.Reference

/-- The return-register value for the L0 comparison of two readable byte extents. -/
def byteEqual (left right : Nat → BitVec 8) (count : Nat) : BitVec 64 :=
  if (List.range count).all (fun i => left i == right i) then 1 else 0

theorem byteEqual_eq_one_iff (left right : Nat → BitVec 8) (count : Nat) :
    byteEqual left right count = 1 ↔ ∀ i, i < count → left i = right i := by
  simp [byteEqual, List.all_eq_true, List.mem_range]

theorem byteEqual_eq_zero_iff (left right : Nat → BitVec 8) (count : Nat) :
    byteEqual left right count = 0 ↔ ∃ i, i < count ∧ left i ≠ right i := by
  cases h : (List.range count).all (fun i => left i == right i) with
  | false =>
    simp only [byteEqual, h, Bool.false_eq_true, ite_false, true_iff]
    simpa [List.mem_range] using List.all_eq_false.mp h
  | true =>
    have equal := (byteEqual_eq_one_iff left right count).mp (by simp [byteEqual, h])
    simp [byteEqual, h]
    intro i inside
    exact equal i inside

end Discv5.Reference
