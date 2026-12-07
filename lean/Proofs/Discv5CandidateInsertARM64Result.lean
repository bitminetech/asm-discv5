import Proofs.Discv5CandidateInsertARM64Readback

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem position_model (initial : State) : remainingPosition initial 0 (count initial) =
    position (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial) := by
  unfold remainingPosition position active
  rw [List.takeWhile_map, List.length_map, List.range_eq_range']
  simp only [Nat.zero_add]
  rfl

theorem active_length (s : State) : (active s).length = count s := by simp [active]

theorem active_read (s : State) (i : Nat) (inside : i < (active s).length) : (active s)[i] = readSlot s i := by
  change ((List.range (count s)).map (readSlot s))[i]'inside = readSlot s i
  simp only [List.getElem_map, List.getElem_range]

theorem active_agrees {s : State} {m : Memory}
    (countSame : count (s.setMem m) = count s)
    (slots : ∀ i < count s, loadCandidate m (slot s i) = readSlot s i) : active (s.setMem m) = active s := by
  apply List.ext_getElem (by rw [active_length, active_length, countSame])
  intro i left right
  rw [active_read _ _ left, active_read _ _ right]
  exact slots i (active_length s ▸ right)

theorem installed_slot {initial : State} (entry : Entry initial) {index j : Nat} (bound : index < capacity)
    (counts : index ≤ count initial) (present : j < min (count initial+1) capacity) {m : Memory}
    (data : DataFrame initial m) (previous : ∀ k < count initial, loadCandidate m (slot initial k) = readSlot initial k) :
    loadCandidate (installed initial index m) (slot initial j) =
      if j < index then readSlot initial j else if j = index then ⟨readNode initial.mem (node initial), 0⟩
        else readSlot initial (j-1) := by
  have top : shiftTop initial < capacity := shiftTop_bounded initial
  have last : min (count initial+1) capacity = shiftTop initial + 1 := by
    have limit := entry.countLimit
    change count initial ≤ 16 at limit
    change min (count initial+1) 16 = min (count initial) 15 + 1
    by_cases below : count initial ≤ 15
    · rw [Nat.min_eq_left (by omega : count initial+1 ≤ 16), Nat.min_eq_left below]
    · rw [Nat.min_eq_right (by omega : 16 ≤ count initial+1), Nat.min_eq_right (by omega : 15 ≤ count initial)]
  have inside : j < capacity := Nat.lt_of_lt_of_le present (Nat.min_le_right ..)
  have upper : j ≤ shiftTop initial := by rw [last] at present; omega
  have topIndex : index ≤ shiftTop initial := by
    have numeric : index < 16 := bound
    exact Nat.le_min.mpr ⟨counts, by omega⟩
  have old : shiftTop initial - (shiftTop initial-index) = index := by omega
  by_cases same : j = index
  · subst j
    simp only [Nat.lt_irrefl, if_false, if_true]
    exact installed_candidate entry bound data
  · have bytes := installed_other entry bound inside same m
    have shifted := shiftTail_slots entry (shiftTop initial) (shiftTop initial-index) top (by omega) m inside
    rw [old] at shifted
    change slotBytes initial (movedMemory initial index m) j = _ at shifted
    rw [shifted] at bytes
    by_cases earlier : j < index
    · rw [if_neg (by omega : ¬ (index < j ∧ j ≤ shiftTop initial))] at bytes
      rw [if_pos earlier]
      exact (candidate_agreement bytes).trans (previous j (by omega))
    · rw [if_pos (show index < j ∧ j ≤ shiftTop initial from ⟨by omega, upper⟩)] at bytes
      rw [if_neg earlier, if_neg same]
      have topCount : shiftTop initial ≤ count initial := Nat.min_le_left ..
      exact (candidate_agreement bytes).trans (previous (j-1) (by omega))

def replaceAt (initial : State) (index : Nat) : List Candidate :=
  ((active initial).take index ++ (⟨readNode initial.mem (node initial), 0⟩ :: (active initial).drop index)).take capacity

theorem replaceAt_length (initial : State) (index : Nat) (counts : index ≤ count initial) :
    (replaceAt initial index).length = min (count initial+1) capacity := by
  simp only [replaceAt, List.length_take, List.length_append, List.length_cons, List.length_drop,
    active_length, Nat.min_eq_left counts]
  rw [show index + (count initial - index + 1) = count initial + 1 by omega, Nat.min_comm]

theorem replaceAt_slot (initial : State) (index j : Nat) (counts : index ≤ count initial)
    (inside : j < (replaceAt initial index).length) :
    (replaceAt initial index)[j] =
      if j < index then readSlot initial j else if j = index then ⟨readNode initial.mem (node initial), 0⟩
        else readSlot initial (j-1) := by
  unfold replaceAt at inside ⊢
  rw [List.getElem_take]
  have front : ((active initial).take index).length = index := by
    rw [List.length_take, active_length, Nat.min_eq_left counts]
  by_cases earlier : j < index
  · have valid : j < ((active initial).take index).length := by rwa [front]
    rw [List.getElem_append_left valid, List.getElem_take, active_read, if_pos earlier]
  · have later : ((active initial).take index).length ≤ j := by rw [front]; omega
    rw [List.getElem_append_right later, if_neg earlier]
    by_cases same : j = index
    · have first : j - ((active initial).take index).length = 0 := by rw [front, same]; omega
      simp only [first, List.getElem_cons_zero, if_pos same]
    · have offset : j - ((active initial).take index).length = (j-index-1)+1 := by rw [front]; omega
      have source : index + (j-index-1) = j-1 := by omega
      simp only [offset, List.getElem_cons_succ, List.getElem_drop, source, active_read, if_neg same]

theorem installed_active {initial : State} (entry : Entry initial) {index : Nat} (bound : index < capacity)
    (counts : index ≤ count initial) {m : Memory} (data : DataFrame initial m)
    (previous : ∀ k < count initial, loadCandidate m (slot initial k) = readSlot initial k) :
    active (initial.setMem (installed initial index m)) = replaceAt initial index := by
  apply List.ext_getElem (by rw [active_length, installed_count, replaceAt_length initial index counts])
  intro j left right
  have valid : j < min (count initial+1) capacity := replaceAt_length initial index counts ▸ right
  rw [active_read _ _ left, replaceAt_slot initial index j counts right]
  exact installed_slot entry bound counts valid data previous

end Discv5.CandidateInsert.ARM64
