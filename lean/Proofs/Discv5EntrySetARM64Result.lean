import Proofs.Discv5EntrySetARM64Reference

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64)

set_option maxRecDepth 12500
set_option maxHeartbeats 2600000

theorem output_slot_bytes {s : State} (entry : Entry s) {o : Outcome}
    (choice : decideUpdate (oldEntries s) (input s).key = o) :
    ∀ i < capacity, ∀ off < slotSize,
      oldByte s (outputMemory s o) i off = outputByte o (input s) (oldByte s s.mem) (count s) i off := by
  have atMost := chosen_bound s
  rw [outcome_native] at choice
  intro i fit off inside
  by_cases isMatch : matched s = true
  · rw [if_pos isMatch] at choice
    subst o
    have slot := Nat.lt_of_lt_of_le (chosen_found isMatch) entry.countBound
    by_cases same : i = chosen s
    · subst i
      simp only [outputMemory, outputByte, if_true]
      have byteAt := install_here entry (spilled s) (chosen s) off inside
      rw [byteAt]
      unfold overwriteByte
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      exact spilled_slot entry slot inside
    · simp only [outputMemory, outputByte, if_neg same]
      rw [install_elsewhere entry _ fit slot same inside]
      exact spilled_slot entry fit inside
  · rw [if_neg isMatch] at choice
    by_cases room : count s < capacity
    · rw [if_pos room] at choice
      subst o
      have slot := Nat.lt_of_le_of_lt atMost room
      let before := countUpdated s (shiftTail s (count s) (count s-chosen s) (spilled s))
      by_cases same : i = chosen s
      · subst i
        simp only [outputMemory, outputByte, if_true]
        rw [install_here entry before (chosen s) off inside]
        unfold overwriteByte
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        rw [shifted_bytes entry room atMost slot inside, if_neg (by omega)]
      · simp only [outputMemory, outputByte, if_neg same]
        rw [install_elsewhere entry _ fit slot same inside]
        exact shifted_bytes entry room atMost fit inside
    · rw [if_neg room] at choice
      subst o
      exact spilled_slot entry fit inside

theorem outcome_count {s : State} (entry : Entry s) :
    let outcome := decideUpdate (oldEntries s) (input s).key
    (outputMemory s outcome).read64 (countAddress s) =
      BitVec.ofNat 64 ((update (oldEntries s) (input s)).2.length) := by
  have orig : (oldEntries s).length = count s := entries_count _ _ _
  have found := chosen_bound s
  have updateShape : update (oldEntries s) (input s) =
      match decideUpdate (oldEntries s) (input s).key with
      | .full => (.full, oldEntries s)
      | .replaced i => (.replaced i, (oldEntries s).set i (input s))
      | .inserted i => (.inserted i, (oldEntries s).take i ++ input s :: (oldEntries s).drop i) := rfl
  dsimp only
  rw [updateShape, outcome_native]
  by_cases same : matched s = true
  · rw [if_pos same]
    change (installMemory s (chosen s) (spilled s)).read64 _ = _
    have fit := Nat.lt_of_lt_of_le (chosen_found same) entry.countBound
    rw [installed_count entry _ fit, spilled_count entry]
    simp [orig]
  · rw [if_neg same]
    by_cases room : count s < capacity
    · rw [if_pos room]
      change (installMemory s (chosen s) (countUpdated s _)).read64 _ = _
      rw [installed_count entry _ (Nat.lt_of_le_of_lt found room)]
      unfold countUpdated
      rw [read64_write64]
      congr 1
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, orig]
      rw [Nat.min_eq_left found]
      omega
    · rw [if_neg room]
      change (spilled s).read64 (countAddress s) = BitVec.ofNat 64 (oldEntries s).length
      rw [spilled_count entry, orig]

private theorem old_entry_at (s : State) (i : Nat) (fit : i < (oldEntries s).length) :
    (oldEntries s)[i] = readSlot s s.mem i :=
  entries_at _ _ _ _ ((entries_count _ _ _ : (oldEntries s).length = count s) ▸ fit)

private theorem inserted_entry (s : State) {index i : Nat} (bound : index ≤ count s)
    (fits : i < ((oldEntries s).take index ++ input s :: (oldEntries s).drop index).length) :
    ((oldEntries s).take index ++ input s :: (oldEntries s).drop index)[i] =
      if i < index then readSlot s s.mem i else if i = index then input s else readSlot s s.mem (i-1) := by
  have front : ((oldEntries s).take index).length = index := by
    rw [List.length_take, show (oldEntries s).length = count s from entries_count _ _ _, Nat.min_eq_left bound]
  by_cases earlier : i < index
  · have valid : i < ((oldEntries s).take index).length := by rwa [front]
    rw [List.getElem_append_left valid, List.getElem_take, old_entry_at, if_pos earlier]
  · have later : ((oldEntries s).take index).length ≤ i := by rw [front]; omega
    rw [List.getElem_append_right later, if_neg earlier]
    by_cases same : i = index
    · have first : i - ((oldEntries s).take index).length = 0 := by rw [front, same]; omega
      simp only [first, List.getElem_cons_zero, if_pos same]
    · have offset : i - ((oldEntries s).take index).length = (i-index-1)+1 := by rw [front]; omega
      have source : index + (i-index-1) = i-1 := by omega
      simp only [offset, List.getElem_cons_succ, List.getElem_drop, source, old_entry_at, if_neg same]

theorem logical_entries {s : State} (entry : Entry s) :
    let out := update (oldEntries s) (input s)
    entries s (outputMemory s out.1) out.2.length = out.2 := by
  have orig : (oldEntries s).length = count s := entries_count _ _ _
  have bound := chosen_bound s
  let o := decideUpdate (oldEntries s) (input s).key
  have byte := output_slot_bytes entry (show decideUpdate (oldEntries s) (input s).key = o from rfl)
  unfold o at byte
  dsimp only
  unfold update
  rw [outcome_native] at byte ⊢
  by_cases matched : matched s = true
  · rw [if_pos matched] at byte ⊢
    simp only
    apply List.ext_getElem (entries_count _ _ _)
    intro i _ hi
    have old : i < count s := by rwa [List.length_set, orig] at hi
    have fit := Nat.lt_of_lt_of_le old entry.countBound
    rw [entries_at _ _ _ _ hi]
    by_cases same : i = chosen s
    · subst i
      rw [List.getElem_set_self hi]
      apply slot_installed entry
      intro k hk
      simpa only [outputByte, if_pos rfl] using byte _ fit _ hk
    · rw [List.getElem_set_ne (Ne.symm same), old_entry_at]
      apply slot_old entry old
      intro k hk
      simpa only [outputByte, if_neg same] using byte _ fit _ hk
  · rw [if_neg matched] at byte ⊢
    by_cases room : count s < capacity
    · rw [if_pos room] at byte ⊢
      simp only
      apply List.ext_getElem (entries_count _ _ _)
      intro i _ hi
      have range : i < count s+1 := by
        simpa only [List.length_append, List.length_take, List.length_cons, List.length_drop,
          orig, Nat.min_eq_left bound, show chosen s + (count s - chosen s + 1) = count s+1 by omega] using hi
      have fit : i < capacity := by omega
      rw [entries_at _ _ _ _ hi, inserted_entry s bound hi]
      by_cases before : i < chosen s
      · rw [if_pos before]
        apply slot_old entry (by omega : i < count s)
        intro k hk
        simpa only [outputByte, if_neg (by omega : i ≠ chosen s),
          if_neg (by omega : ¬ (chosen s < i ∧ i ≤ count s))] using byte _ fit _ hk
      · rw [if_neg before]
        by_cases here : i = chosen s
        · rw [if_pos here]
          subst i
          apply slot_installed entry
          intro k hk
          simpa only [outputByte, if_true] using byte _ fit _ hk
        · rw [if_neg here]
          apply slot_old entry (by omega : i-1 < count s)
          intro k hk
          simpa only [outputByte, if_neg here,
            if_pos (by omega : chosen s < i ∧ i ≤ count s)] using byte _ fit _ hk
    · rw [if_neg room] at byte ⊢
      simp only
      apply List.ext_getElem (entries_count _ _ _)
      intro i _ hi
      have old : i < count s := by simpa only [orig] using hi
      have fit := Nat.lt_of_lt_of_le old entry.countBound
      rw [entries_at _ _ _ _ hi, old_entry_at]
      apply slot_old entry old
      intro k hk
      exact byte i fit k hk

theorem run_result {s t : State} {trace : List Event} (entry : Entry s) (run : Run s t trace) :
    Result s t := by
  have updateOutcome : (update (oldEntries s) (input s)).1 = decideUpdate (oldEntries s) (input s).key := by
    unfold update; split <;> rename_i heq <;> exact heq.symm
  let out := update (oldEntries s) (input s)
  change out.1 = _ at updateOutcome
  change t.readReg64 .x0 = returnCode out.1 ∧
    t.mem.read64 (countAddress s) = BitVec.ofNat 64 out.2.length ∧
    (entries s t.mem out.2.length).map Discv5.EntrySet.Entry.enrPair = out.2.map Discv5.EntrySet.Entry.enrPair ∧
    (∀ i < capacity, ∀ off < slotSize, oldByte s t.mem i off = outputByte out.1 (input s) (oldByte s s.mem) (count s) i off) ∧ _
  refine ⟨?_, ?_, ?_, ?_, run.frame.outside⟩
  · exact run.code.trans (congrArg returnCode updateOutcome.symm)
  · rw [run.memory]
    exact outcome_count entry
  · rw [run.memory, ← updateOutcome]
    exact congrArg (List.map Discv5.EntrySet.Entry.enrPair) (logical_entries entry)
  · rw [run.memory, updateOutcome]
    exact output_slot_bytes entry rfl

end Discv5.EntrySet.ARM64
