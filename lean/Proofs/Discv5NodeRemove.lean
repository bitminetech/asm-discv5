import Reference.Discv5NodeRemove

namespace Discv5.Reference.NodeRemove

open NodeCount (Slot)

theorem scan_succ (data : Nat → Slot) (bucket : BitVec 8) (n : Nat) :
    scan data bucket (n+1) = update data bucket (scan data bucket n) n := by
  simp [scan, List.range_succ, List.foldl_append]

def Newest (data : Nat → Slot) (bucket : BitVec 8) (n : Nat) : Option Nat → Prop
  | none => ∀ i < n, qualifies bucket (data i) = false
  | some best =>
    best < n ∧ qualifies bucket (data best) = true ∧
      ∀ i < n, qualifies bucket (data i) = true →
        (data i).added.toNat < (data best).added.toNat ∨
          ((data i).added = (data best).added ∧ i ≤ best)

theorem scan_newest (data : Nat → Slot) (bucket : BitVec 8) (n : Nat) :
    Newest data bucket n (scan data bucket n) := by
  induction n with
  | zero => simp [scan, Newest]
  | succ n previous =>
    rw [scan_succ]
    by_cases eligible : qualifies bucket (data n) = true
    · simp only [update, eligible, if_true]
      cases current : scan data bucket n with
      | none =>
        simp only [current, Newest] at previous ⊢
        refine ⟨by omega, eligible, ?_⟩
        intro i inside chosen
        by_cases last : i = n
        · simp [last]
        · simp [previous i (by omega)] at chosen
      | some old =>
        simp only [current, Newest] at previous
        by_cases prior : (data n).added.toNat < (data old).added.toNat
        · have compare : (data n).added.ult (data old).added = true := by simp [BitVec.ult, prior]
          simp only [compare, if_true, Newest]
          refine ⟨by omega, previous.2.1, ?_⟩
          intro i inside chosen
          by_cases last : i = n
          · exact .inl (last.symm ▸ prior)
          · exact previous.2.2 i (by omega) chosen
        · have compare : (data n).added.ult (data old).added = false := by simp [BitVec.ult, prior]
          simp only [compare, Bool.false_eq_true, if_false, Newest]
          refine ⟨by omega, eligible, ?_⟩
          intro i inside chosen
          by_cases last : i = n
          · simp [last]
          · rcases previous.2.2 i (by omega) chosen with smaller | ⟨equal, position⟩
            · exact .inl (by omega)
            · by_cases tie : (data i).added = (data n).added
              · exact .inr ⟨tie, by omega⟩
              · have eq := congrArg BitVec.toNat equal
                have neq : (data i).added.toNat ≠ (data n).added.toNat :=
                  fun h => tie (BitVec.eq_of_toNat_eq h)
                exact .inl (by omega)
    · simp only [update, if_neg eligible]
      cases current : scan data bucket n with
      | none =>
        simp only [current, Newest] at previous ⊢
        intro i inside
        by_cases last : i = n
        · simp [last, Bool.eq_false_iff.mpr eligible]
        · exact previous i (by omega)
      | some old =>
        simp only [current, Newest] at previous ⊢
        refine ⟨by omega, previous.2.1, ?_⟩
        intro i inside chosen
        by_cases last : i = n
        · exact False.elim (eligible (last ▸ chosen))
        · exact previous.2.2 i (by omega) chosen

theorem scan_index {data : Nat → Slot} {bucket : BitVec 8} {n best : Nat}
    (chosen : scan data bucket n = some best) : best < n := by
  have spec := scan_newest data bucket n
  rw [chosen] at spec
  exact spec.1

/-- Erasing a member marker cannot alter replacement eligibility. The
data projection for the scan can therefore use the actual post-clear memory. -/
theorem scan_congr {a b : Nat → Slot} {bucket : BitVec 8} {n : Nat}
    (eligibility : ∀ i < n, qualifies bucket (a i) = qualifies bucket (b i))
    (timestamps : ∀ i < n, (a i).added = (b i).added) :
    scan a bucket n = scan b bucket n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same := ih (fun i inside => eligibility i (by omega))
      (fun i inside => timestamps i (by omega))
    rw [scan_succ, scan_succ, same]
    unfold update
    rw [eligibility n (by omega)]
    cases picked : scan b bucket n with
    | none => rfl
    | some old =>
      dsimp only
      rw [timestamps n (by omega), timestamps old (by have := scan_index picked; omega)]

end Discv5.Reference.NodeRemove
