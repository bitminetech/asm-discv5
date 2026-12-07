import Reference.Discv5NodeCount

namespace Discv5.Reference.NodeCount

def scanSlots (table : Nat → Slot) (bucket kind : BitVec 64) (n : Nat) : Result :=
  (List.range n).foldl (update table bucket kind) {}

theorem prefix_succ (table : Nat → Slot) (bucket kind : BitVec 64) (n : Nat) :
    scanSlots table bucket kind (n + 1) = update table bucket kind (scanSlots table bucket kind n) n := by
  simp [scanSlots, List.range_succ, List.foldl_append]

private theorem update_count (table : Nat → Slot) (bucket kind : BitVec 64) (r : Result) (i : Nat) :
    (update table bucket kind r i).count = r.count + if qualifies bucket kind (table i) then 1 else 0 := by
  by_cases free : (table i).marker = 0#8
  · simp [update, free, qualifies]
  · by_cases matchAt : qualifies bucket kind (table i) = true <;>
      simp [update, free, matchAt]

theorem prefix_count (table : Nat → Slot) (bucket kind : BitVec 64) (n : Nat) :
    (scanSlots table bucket kind n).count =
      ((List.range n).filter (fun i => qualifies bucket kind (table i))).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ, update_count, ih, List.range_succ, List.filter_append, List.length_append]
    by_cases h : qualifies bucket kind (table n) = true <;> simp [h]

theorem prefix_free (table : Nat → Slot) (bucket kind : BitVec 64) (n : Nat) :
    (scanSlots table bucket kind n).free =
      (List.range n).find? (fun i => (table i).marker == 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ, List.range_succ, List.find?_append]
    by_cases free : (table n).marker = 0#8
    · simp [update, free, ih]
    · simp only [update, if_neg free]
      split <;> simp [ih, free]

def OldestSpec (table : Nat → Slot) (bucket kind : BitVec 64) (n : Nat) : Option Nat → Prop
  | none => ∀ i < n, qualifies bucket kind (table i) = false
  | some best =>
    best < n ∧ qualifies bucket kind (table best) = true ∧
      ∀ i < n, qualifies bucket kind (table i) = true →
        (table best).added.toNat < (table i).added.toNat ∨
          ((table best).added = (table i).added ∧ best ≤ i)

theorem prefix_oldest (table : Nat → Slot) (bucket kind : BitVec 64) (n : Nat) :
    OldestSpec table bucket kind n (scanSlots table bucket kind n).oldest := by
  induction n with
  | zero => simp [scanSlots, OldestSpec]
  | succ n ih =>
    have previous := ih
    let r := scanSlots table bucket kind n
    change OldestSpec table bucket kind n r.oldest at previous
    rw [prefix_succ]
    change OldestSpec table bucket kind (n + 1) (update table bucket kind r n).oldest
    have kept (excluded : qualifies bucket kind (table n) = false) :
        OldestSpec table bucket kind (n + 1) r.oldest := by
      cases older : r.oldest with
      | none =>
        simp only [older, OldestSpec] at previous ⊢
        intro i inside
        by_cases last : i = n
        · simpa [last] using excluded
        · exact previous i (by omega)
      | some best =>
        simp only [older, OldestSpec] at previous ⊢
        refine ⟨by omega, previous.2.1, ?_⟩
        intro i inside included
        by_cases last : i = n
        · simp [last, excluded] at included
        · exact previous.2.2 i (by omega) included
    by_cases free : (table n).marker = 0#8
    · have excluded : qualifies bucket kind (table n) = false := by simp [qualifies, free]
      simpa [update, free] using kept excluded
    · cases included : qualifies bucket kind (table n) with
      | false => simpa [update, free, included] using kept included
      | true =>
        simp only [update, free, if_false, included, if_true]
        cases older : r.oldest with
        | none =>
          simp only [older, OldestSpec] at previous ⊢
          refine ⟨by omega, included, ?_⟩
          intro i inside selected
          by_cases last : i = n
          · simp [last]
          · simp [previous i (by omega)] at selected
        | some best =>
          simp only [older, OldestSpec] at previous ⊢
          by_cases improved : (table n).added.toNat < (table best).added.toNat
          · have decision : (table n).added.ult (table best).added = true := by
              simp [BitVec.ult, improved]
            rw [if_pos decision]
            refine ⟨by omega, included, ?_⟩
            intro i inside selected
            by_cases last : i = n
            · simp [last]
            · rcases previous.2.2 i (by omega) selected with smaller | ⟨same, _⟩
              · exact .inl (Nat.lt_trans improved smaller)
              · exact .inl (same ▸ improved)
          · have decision : ¬ (table n).added.ult (table best).added = true := by
              simp [BitVec.ult, improved]
            rw [if_neg decision]
            refine ⟨by omega, previous.2.1, ?_⟩
            intro i inside selected
            by_cases last : i = n
            · subst i
              by_cases tie : (table best).added = (table n).added
              · exact .inr ⟨tie, by omega⟩
              · have distinct : (table best).added.toNat ≠ (table n).added.toNat :=
                  fun same => tie (BitVec.eq_of_toNat_eq same)
                exact .inl (by omega)
            · exact previous.2.2 i (by omega) selected

end Discv5.Reference.NodeCount
