import Proofs.Discv5CandidateInsertX86_64Outcome

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem active_length (initial current : Cpu) :
    (active initial current).length = (current.mem.readSize .q (countAddress initial)).toNat := by simp [active]

theorem active_read (initial current : Cpu) (i : Nat) (inside : i < (active initial current).length) :
    (active initial current)[i] = readSlot initial current i := by
  change ((List.range (current.mem.readSize .q (countAddress initial)).toNat).map (readSlot initial current))[i]'inside = _
  simp only [List.getElem_map, List.getElem_range]

def replaceAt (initial : Cpu) (index : Nat) : List Candidate :=
  ((active initial initial).take index ++ (⟨readNode initial.mem (node initial), 0⟩ :: (active initial initial).drop index)).take capacity

theorem replaceAt_length (initial : Cpu) (index : Nat) (counts : index ≤ count initial) :
    (replaceAt initial index).length = min (count initial+1) capacity := by
  simp only [replaceAt, List.length_take, List.length_append, List.length_cons, List.length_drop,
    active_length]
  change min capacity (min index (count initial) + (count initial - index + 1)) = _
  rw [Nat.min_eq_left counts]
  rw [show index + (count initial - index + 1) = count initial + 1 by omega, Nat.min_comm]

theorem replaceAt_slot (initial : Cpu) (index j : Nat) (counts : index ≤ count initial)
    (inside : j < (replaceAt initial index).length) :
    (replaceAt initial index)[j] =
      if j < index then readSlot initial initial j else if j = index then ⟨readNode initial.mem (node initial), 0⟩
        else readSlot initial initial (j-1) := by
  unfold replaceAt at inside ⊢
  rw [List.getElem_take]
  have front : ((active initial initial).take index).length = index := by
    rw [List.length_take, active_length, ← count, Nat.min_eq_left counts]
  by_cases earlier : j < index
  · have valid : j < ((active initial initial).take index).length := by rwa [front]
    rw [List.getElem_append_left valid, List.getElem_take, active_read, if_pos earlier]
  · have later : ((active initial initial).take index).length ≤ j := by rw [front]; omega
    rw [List.getElem_append_right later, if_neg earlier]
    by_cases same : j = index
    · have first : j - ((active initial initial).take index).length = 0 := by rw [front, same]; omega
      simp only [first, List.getElem_cons_zero, if_pos same]
    · have offset : j - ((active initial initial).take index).length = (j-index-1)+1 := by rw [front]; omega
      have source : index + (j-index-1) = j-1 := by omega
      simp only [offset, List.getElem_cons_succ, List.getElem_drop, source, active_read, if_neg same]

theorem outcome_active {initial final : Cpu} {index : Nat} (counts : index ≤ count initial)
    (countSame : (final.mem.readSize .q (countAddress initial)).toNat = min (count initial+1) capacity)
    (slots : ∀ j, j < capacity → loadCandidate final.mem (slot initial j) =
      if j = index then ⟨readNode initial.mem (node initial), 0⟩
      else readSlot initial initial (if index < j ∧ j ≤ lastSlot initial then j - 1 else j)) :
    active initial final = replaceAt initial index := by
  apply List.ext_getElem (by rw [active_length, countSame, replaceAt_length initial index counts])
  intro j left right
  have within : j < min (count initial+1) capacity := replaceAt_length initial index counts ▸ right
  have jBound : j < capacity := Nat.lt_of_lt_of_le within (Nat.min_le_right ..)
  have upper : j ≤ lastSlot initial := by
    unfold lastSlot
    apply Nat.le_min.mpr
    constructor
    · have h := Nat.lt_of_lt_of_le within (Nat.min_le_left (count initial + 1) capacity)
      omega
    · change j ≤ 15
      change j < 16 at jBound
      omega
  rw [active_read _ _ _ left, replaceAt_slot initial index j counts right]
  change loadCandidate final.mem (slot initial j) = _
  rw [slots j jBound]
  by_cases earlier : j < index
  · simp [earlier, show j ≠ index by omega, show ¬index < j by omega]
  · by_cases equal : j = index
    · simp [equal]
    · simp [earlier, equal, show index < j by omega, upper]

end Discv5.CandidateInsert.X86_64
