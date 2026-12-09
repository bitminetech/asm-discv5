import Proofs.Discv5EntrySetX86_64InsertBytes

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem entries_count (s : Cpu) (m : Mem) (n : Nat) : (entries s m n).length = n := by
  simp [entries]

theorem entries_at (s : Cpu) (m : Mem) (n i : Nat) (fit : i < n) :
    (entries s m n)[i]'(by simpa [entries] using fit) = readSlot s m i := by
  simp [entries, List.getElem_range]

theorem slot_read_at (s : Cpu) (mem : Mem) (slot start size : Nat) {i : Nat} (fit : i < size) :
    (byteList mem (slotAddress s slot + BitVec.ofNat 64 start) size)[i]'(by simpa [byteList] using fit) =
      slotByte s mem slot (start+i) := by
  simp [byteList,slotByte, List.getElem_range, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem input_valid {g : Grants} {s : Cpu} (entry : Entry g s) : (input s).Valid := by
  obtain ⟨nonzero, keyFits⟩ := entry.keys
  have valueFits := entry.values
  unfold Discv5.EntrySet.Entry.Valid input
  simpa [byteList,keyLoan,valueLoan] using And.intro nonzero (And.intro keyFits valueFits)

theorem slot_matches {s : Cpu} {mem : Mem} {i : Nat} {wanted : Discv5.EntrySet.Entry}
    (valid : wanted.Valid)
    (keyTag : slotByte s mem i 0 = UInt8.ofNat wanted.key.length)
    (valTag : slotByte s mem i 1 = UInt8.ofNat wanted.value.length)
    (keys : ∀ j (fits : j < wanted.key.length), slotByte s mem i (keyOffset+j) = wanted.key[j])
    (values : ∀ j (fits : j < wanted.value.length), slotByte s mem i (valueOffset+j) = wanted.value[j]) :
    readSlot s mem i = wanted := by
  obtain ⟨_, keyFits, valFits⟩ := valid
  have kk : wanted.key.length < 256 := by change wanted.key.length ≤ 16 at keyFits; omega
  have vv : wanted.value.length < 256 := by change wanted.value.length ≤ 64 at valFits; omega
  have kLen : (slotByte s mem i 0).toNat = wanted.key.length := by
    rw [keyTag]
    change wanted.key.length % 256 = wanted.key.length
    exact Nat.mod_eq_of_lt kk
  have vLen : (slotByte s mem i 1).toNat = wanted.value.length := by
    rw [valTag]
    change wanted.value.length % 256 = wanted.value.length
    exact Nat.mod_eq_of_lt vv
  unfold readSlot
  rw [kLen, vLen]
  congr 1
  · apply List.ext_getElem (by simp [byteList])
    intro j _ hj
    rw [slot_read_at _ _ _ _ _ hj]
    exact keys j hj
  · apply List.ext_getElem (by simp [byteList])
    intro j _ hj
    rw [slot_read_at _ _ _ _ _ hj]
    exact values j hj

theorem byteList_length (m : Mem) (base : Address) (n : Nat) : (byteList m base n).length = n := by simp [byteList]

theorem slot_old {g : Grants} {s : Cpu} (entry : Entry g s) {mem : Mem} {i j : Nat} (used : j < count s)
    (same : ∀ off < slotSize, slotByte s mem i off = slotByte s s.mem j off) :
    readSlot s mem i = readSlot s s.mem j := by
  have source := entries_at s s.mem (count s) j used
  have valid := entry.validSlots _ (source ▸ List.getElem_mem (by change j < (entries s s.mem (count s)).length; rwa [entries_count]))
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply slot_matches valid
  · rw [same 0 (by decide)]
    change slotByte s s.mem j 0 = UInt8.ofNat (readSlot s s.mem j).key.length
    unfold readSlot
    rw [byteList_length]
    exact Eq.symm UInt8.ofNat_toNat
  · rw [same 1 (by decide)]
    change slotByte s s.mem j 1 = UInt8.ofNat (readSlot s s.mem j).value.length
    unfold readSlot
    rw [byteList_length]
    exact Eq.symm UInt8.ofNat_toNat
  · intro k hk
    have fits : keyOffset+k < slotSize := by
      change keyOffset+k < 96
      change 8+k < 96
      change (readSlot s s.mem j).key.length ≤ 16 at keyFit
      omega
    rw [same _ fits]
    have tagFit : k < (slotByte s s.mem j 0).toNat := by
      simpa only [readSlot, byteList_length] using hk
    exact (slot_read_at s s.mem j keyOffset _ tagFit).symm
  · intro k hk
    have fits : valueOffset+k < slotSize := by
      change 24+k < 96
      change (readSlot s s.mem j).value.length ≤ 64 at valFit
      omega
    rw [same _ fits]
    have tagFit : k < (slotByte s s.mem j 1).toNat := by
      simpa only [readSlot, byteList_length] using hk
    exact (slot_read_at s s.mem j valueOffset _ tagFit).symm

theorem slot_installed {g : Grants} {s : Cpu} (entry : Entry g s) {mem : Mem} {i : Nat}
    (same : ∀ off < slotSize, slotByte s mem i off = overwriteByte (input s) (slotByte s s.mem i) off) :
    readSlot s mem i = input s := by
  have valid := input_valid entry
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply slot_matches valid
  · rw [same 0 (by decide)]
    simp [overwriteByte]
  · rw [same 1 (by decide)]
    simp [overwriteByte]
  · intro k hk
    have fits : keyOffset+k < slotSize := by change 8+k < 96; change (input s).key.length ≤ 16 at keyFit; omega
    rw [same _ fits]
    have key : keyOffset ≤ keyOffset+k ∧ keyOffset+k < keyOffset + (input s).key.length := by omega
    have lower : keyOffset+k ≠ 0 := by change 8+k ≠ 0; omega
    have lower' : keyOffset+k ≠ 1 := by change 8+k ≠ 1; omega
    simp only [overwriteByte, if_neg lower, if_neg lower', if_pos key, Nat.add_sub_cancel_left]
    exact getElem!_pos (input s).key k hk
  · intro k hk
    have fits : valueOffset+k < slotSize := by change 24+k < 96; change (input s).value.length ≤ 64 at valFit; omega
    rw [same _ fits]
    have value : valueOffset ≤ valueOffset+k ∧ valueOffset+k < valueOffset + (input s).value.length := by omega
    have key : ¬ (keyOffset ≤ valueOffset+k ∧ valueOffset+k < keyOffset + (input s).key.length) := by
      change ¬ (8 ≤ 24+k ∧ 24+k < 8+(input s).key.length)
      change (input s).key.length ≤ 16 at keyFit
      omega
    have lower : valueOffset+k ≠ 0 := by change 24+k ≠ 0; omega
    have lower' : valueOffset+k ≠ 1 := by change 24+k ≠ 1; omega
    simp only [overwriteByte, if_neg lower, if_neg lower', if_neg key, if_pos value, Nat.add_sub_cancel_left]
    exact getElem!_pos (input s).value k hk


private theorem old_entry_at (s : Cpu) (i : Nat) (fit : i < (oldEntries s).length) :
    (oldEntries s)[i] = readSlot s s.mem i :=
  entries_at _ _ _ _ ((entries_count _ _ _ : (oldEntries s).length = count s) ▸ fit)

private theorem inserted_entry (s : Cpu) {index i : Nat} (bound : index ≤ count s)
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

theorem logical_entries {g : Grants} {s t : Cpu} {events : List Event} (entry : Entry g s) (done : Completed s t events) :
    let out := update (oldEntries s) (input s)
    entries s (t.mem) out.2.length = out.2 := by
  have orig : (oldEntries s).length = count s := entries_count _ _ _
  have bound := selected_bound s
  have byte (i : Nat) (fit : i < capacity) (off : Nat) (inside : off < slotSize) :=
    every_run_slot_bytes entry done fit inside
  dsimp only
  unfold update
  rw [outcome_native] at byte ⊢
  by_cases matched : (scan (input s).key (oldEntries s)).2 = true
  · rw [if_pos matched] at byte ⊢
    simp only
    apply List.ext_getElem (entries_count _ _ _)
    intro i _ hi
    have old : i < count s := by rwa [List.length_set, orig] at hi
    have fit := Nat.lt_of_lt_of_le old entry.countBound
    rw [entries_at _ _ _ _ hi]
    by_cases same : i = selected s
    · subst i
      rw [List.getElem_set_self hi]
      apply slot_installed entry
      intro k hk
      simpa only [outputByte, if_pos rfl] using byte _ fit _ hk
    · rw [List.getElem_set_ne (Ne.symm same), old_entry_at]
      apply slot_old entry old
      intro k hk
      simpa only [outputByte, if_neg same] using byte _ fit _ hk
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr matched
    rw [newKey] at byte ⊢
    simp only [Bool.false_eq_true, if_false] at byte ⊢
    by_cases room : count s < capacity
    · rw [if_pos room] at byte ⊢
      simp only
      apply List.ext_getElem (entries_count _ _ _)
      intro i _ hi
      have range : i < count s+1 := by
        simpa only [List.length_append, List.length_take, List.length_cons, List.length_drop,
          orig, Nat.min_eq_left bound, show selected s + (count s - selected s + 1) = count s+1 by omega] using hi
      have fit : i < capacity := by omega
      rw [entries_at _ _ _ _ hi, inserted_entry s bound hi]
      by_cases before : i < selected s
      · rw [if_pos before]
        apply slot_old entry (by omega : i < count s)
        intro k hk
        simpa only [outputByte, if_neg (by omega : i ≠ selected s),
          if_neg (by omega : ¬ (selected s < i ∧ i ≤ count s))] using byte _ fit _ hk
      · rw [if_neg before]
        by_cases here : i = selected s
        · rw [if_pos here]
          subst i
          apply slot_installed entry
          intro k hk
          simpa only [outputByte, if_true] using byte _ fit _ hk
        · rw [if_neg here]
          apply slot_old entry (by omega : i-1 < count s)
          intro k hk
          simpa only [outputByte, if_neg here,
            if_pos (by omega : selected s < i ∧ i ≤ count s)] using byte _ fit _ hk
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

theorem every_run_frame {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) : DataFrame s t.mem := by
  by_cases same : (scan (input s).key (oldEntries s)).2 = true
  · obtain ⟨_,u,_,_,complete,_,_,_,_,frame⟩ := replace_run entry _root_.X86_64.discv5_copy.equal same
    obtain ⟨rfl,_⟩ := completed_unique entry done complete
    exact frame
  · have newKey : (scan (input s).key (oldEntries s)).2 = false := Bool.eq_false_iff.mpr same
    by_cases room : count s < capacity
    · obtain ⟨u,other,complete,_,_,_,frame,_⟩ := insert_run entry _root_.X86_64.discv5_copy.equal newKey room
      obtain ⟨rfl,_⟩ := completed_unique entry done complete
      exact frame
    · have full : count s = capacity := by have bound := entry.countBound; omega
      have outside := (every_full_run_rolls_back entry full newKey done).2.1
      exact ⟨fun a hs _ => outside a hs⟩

theorem every_run_result {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) : Result s t := by
  have status := every_run_status entry done
  have counted := every_run_count entry done
  have decoded := logical_entries entry done
  have byte (i : Nat) (fit : i < capacity) (off : Nat) (inside : off < slotSize) :=
    every_run_slot_bytes entry done fit inside
  have exterior := (every_run_frame entry done).exterior
  cases h : decideUpdate (oldEntries s) (input s).key <;>
    simp only [Result,update,h] at status counted decoded byte ⊢ <;>
    exact ⟨status,counted,congrArg (List.map Discv5.EntrySet.Entry.enrPair) decoded,byte,exterior⟩

end Discv5.EntrySet.X86_64
