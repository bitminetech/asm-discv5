import Proofs.Discv5EntrySetARM64Grant

namespace Discv5.EntrySet.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Zero.ARM64 (Within)

set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

private theorem covers {r : Region} (valid : r.Valid) {off width : Nat}
    (fit : off + width ≤ r.size) : Span r (r.base + BitVec.ofNat 64 off) width :=
  fun i hi => within_piece r valid fit ⟨i, hi, rfl⟩

private theorem slot_covers {s : State} (entry : Entry s) {i off width : Nat}
    (slot : i < capacity) (fit : off + width ≤ slotSize) :
    Span (table s) (slotAddress s i + BitVec.ofNat 64 off) width := by
  rw [← slot_region_base s i off width]
  exact fun k hk => slot_subset entry slot fit ⟨k, hk, rfl⟩

private theorem key_grant {s : State} (entry : Entry s) {a b : Address}
    (l r : List UInt8) (i n : Nat) (fits : i+n ≤ min l.length r.length)
    (left : ∀ j < l.length, Span (table s) (a + BitVec.ofNat 64 j) 1)
    (right : ∀ j < r.length, Span (keyLoan s) (b + BitVec.ofNat 64 j) 1) :
    AllGranted s (keyRetirement s a b l r i n) := by
  induction n generalizing i with
  | zero => unfold keyRetirement; split <;> exact marked_list_grant entry _
  | succ n ih =>
    simp only [keyRetirement, List.append_assoc]
    apply AllGranted.append (marked_list_grant entry _)
    apply AllGranted.append
    · unfold byteCompareEvents
      apply AllGranted.append
      · apply AllGranted.cons (read_grant entry 27 (by simp [readRegions]) (left i (by omega)))
        apply AllGranted.cons (read_grant entry 28 (by simp [readRegions]) (right i (by omega)))
        exact AllGranted.cons (marked_grant entry 29) (AllGranted.cons (marked_grant entry 30) (.nil s))
      · split
        · exact .nil s
        · exact .cons (marked_grant entry 31) (.nil s)
    · split
      · exact .append (.cons (marked_grant entry 32) (.cons (marked_grant entry 33) (.nil s)))
          (ih (i+1) (by omega))
      · exact .nil s

private theorem table_grant {s : State} (entry : Entry s) (keys : List (List UInt8)) (i : Nat)
    (bounds : i + keys.length ≤ capacity) (old : ∀ key ∈ keys, key.length ≤ keyCapacity) :
    AllGranted s (tableRetirement s (input s).key i keys) := by
  induction keys generalizing i with
  | nil => exact .cons (marked_grant entry 14) (.cons (marked_grant entry 15) (.nil s))
  | cons k ks ih =>
    simp only [tableRetirement, List.append_assoc]
    apply AllGranted.append (.cons (marked_grant entry 14) (.cons (marked_grant entry 15) (.nil s)))
    apply AllGranted.append (marked_list_grant entry _)
    have slot : i < capacity := by simp only [List.length_cons] at bounds; omega
    have tag : Span (table s) (slotAddress s i) 1 := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
        (slot_covers entry (off:=0) (width:=1) slot (by decide))
    apply AllGranted.append (.cons (read_grant entry 20 (by simp [readRegions]) tag)
      (.cons (marked_grant entry 21) (.cons (marked_grant entry 22) (.nil s))))
    apply AllGranted.append
    · apply key_grant entry _ _ _ _ (by simp)
      · intro j hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have length := old k (List.mem_cons_self ..)
        exact slot_covers entry slot (by change 8+j+1 ≤ 96; change k.length ≤ 16 at length; omega)
      · intro j hj
        have length : (input s).key.length = (keyLoan s).size := by simp [input, readBytes_length]
        exact covers (entry.readValid (keyLoan s) (by simp [readRegions])) (by omega)
    · split
      · exact .append (.cons (marked_grant entry 36) (.cons (marked_grant entry 37) (.nil s)))
          (ih (i+1) (by simp only [List.length_cons] at bounds; omega)
            (fun k h => old k (List.mem_cons_of_mem _ h)))
      · exact .nil s

private theorem count_span {s : State} (entry : Entry s) : Span (table s) (countAddress s) 8 := by
  intro i hi
  exact offset_in (entry.readValid (table s) (by simp [readRegions])) (by change i < 8+capacity*slotSize; omega)

private theorem stack_cover {s : State} (entry : Entry s) {off : Nat}
    (fit : off+16 ≤ 96) : Span (stack s) ((stack s).base + BitVec.ofNat 64 off) 16 :=
  covers (stack_valid entry) fit

private theorem save_grant {s : State} (entry : Entry s) (n : Nat) (fit : n ≤ 5) :
    AllGranted s ((Discv5.Bucket.ARM64.saveTrace s n).map Event.caller) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    rw [Discv5.Bucket.ARM64.saveTrace, List.map_append]
    apply AllGranted.append (ih (by omega))
    have site : n+2 < 81 := by omega
    change AllGranted s [.caller ⟨sitePC s.pc ⟨n+2,site⟩, none,
      some ((stack s).base + BitVec.ofNat 64 (16*(n+1)), 16)⟩]
    exact .cons (write_grant entry ⟨n+2,site⟩ (by simp [writeRegions]) (stack_cover entry (by omega))) (.nil s)

private theorem prepare_grant {s : State} (entry : Entry s) : AllGranted s (prepareTrace s) := by
  have top : Span (stack s) (stack s).base 16 := by simpa using stack_cover entry (off:=0) (by decide)
  have head : Granted s (.caller ⟨s.pc, none, some ((stack s).base,16)⟩) := by
    simpa [sitePC] using write_grant entry 0 (by simp [writeRegions]) top
  unfold prepareTrace Discv5.Bucket.ARM64.setupTrace
  rw [List.map_append]
  simp only [List.append_assoc]
  apply AllGranted.append (.cons head (.cons (marked_grant entry 1) (.nil s)))
  exact .append (save_grant entry 5 (by decide))
    (.append (marked_list_grant entry _) (.cons (read_grant entry 12 (by simp [readRegions])
      (count_span entry)) (.cons (marked_grant entry 13) (.nil s))))

private theorem restore_grant {s : State} (entry : Entry s) (n : Nat) (fit : n ≤ 5) :
    AllGranted s ((restoreTrace s n).map Event.caller) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    rw [restoreTrace, List.map_append]
    apply AllGranted.append (ih (by omega))
    have inside : Span (stack s) (Discv5.Bucket.ARM64.slot (stack s).base (2*(5-n))) 16 := by
      unfold Discv5.Bucket.ARM64.slot
      exact stack_cover entry (by omega)
    exact .cons (read_grant entry (restoreSite n) (by simp [readRegions]) inside) (.nil s)

theorem final_grant {s : State} (entry : Entry s) (o : Outcome) : AllGranted s (finalRetirement s o) := by
  unfold finalRetirement finishTrace
  apply AllGranted.append
  · split
    · exact .cons (marked_grant entry 73) (.nil s)
    · exact .cons (marked_grant entry 71) (.cons (marked_grant entry 72) (.nil s))
  · rw [List.map_append]
    have top : Span (stack s) (stack s).base 16 := by simpa using stack_cover entry (off:=0) (by decide)
    exact .append (restore_grant entry 5 (by decide)) (.cons (read_grant entry 79 (by simp [readRegions]) top)
      (.cons (marked_grant entry 80) (.nil s)))

private theorem shift_grant {s : State} (entry : Entry s) (n top : Nat) (fit : top < capacity)
    (lower : n ≤ top) : AllGranted s (shiftRetirement s top n) := by
  induction n generalizing top with
  | zero => exact .cons (marked_grant entry 44) (.cons (marked_grant entry 45) (.nil s))
  | succ n ih =>
    simp only [shiftRetirement, List.append_assoc]
    apply AllGranted.append (marked_list_grant entry _)
    apply AllGranted.append
    · apply copy_grant entry (r:=table s) (w:=table s) (by simp [readRegions]) (by simp [writeRegions])
      · intro a belongs
        exact slot_subset entry (by omega : top-1 < capacity) (off:=0) (by simp) belongs
      · intro a belongs
        exact slot_subset entry fit (off:=0) (by simp) belongs
    · exact .append (.cons (marked_grant entry 53) (.cons (marked_grant entry 54) (.nil s)))
        (ih (top-1) (by omega) (by omega))

private theorem place_grant {s : State} (entry : Entry s) {i : Nat} (fit : i < capacity) :
    AllGranted s (placeRetirement s i) := by
  simp only [placeRetirement, installTrace, List.append_assoc]
  apply AllGranted.append (marked_list_grant entry _)
  have tag : Span (table s) (slotAddress s i) 1 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using
      (slot_covers entry (off:=0) (width:=1) fit (by decide))
  apply AllGranted.append (.cons (write_grant entry 61 (by simp [writeRegions]) tag)
    (.cons (write_grant entry 62 (by simp [writeRegions]) (slot_covers entry (off:=1) fit (by decide))) (.nil s)))
  apply AllGranted.append (marked_list_grant entry _)
  apply AllGranted.append
  · apply copy_grant entry (r:=keyLoan s) (w:=table s) (by simp [readRegions]) (by simp [writeRegions])
    · exact fun _ => within_region _ (entry.readValid (keyLoan s) (by simp [readRegions]))
    · intro a belongs
      have size : keyOffset + keyLength s ≤ slotSize := by
        have h := entry.keySize.2
        change keyLength s ≤ 16 at h
        change 8 + keyLength s ≤ 96
        omega
      exact slot_subset entry fit size (by simpa only [slot_region_base] using belongs)
  apply AllGranted.append (marked_list_grant entry _)
  apply copy_grant entry (r:=valueLoan s) (w:=table s) (by simp [readRegions]) (by simp [writeRegions])
  · exact fun _ => within_region _ (entry.readValid (valueLoan s) (by simp [readRegions]))
  · intro a belongs
    have size : valueOffset + valueLength s ≤ slotSize := by
      have h := entry.valueSize
      change valueLength s ≤ 64 at h
      change 24 + valueLength s ≤ 96
      omega
    exact slot_subset entry fit size (by simpa only [slot_region_base] using belongs)

theorem body_grant {s : State} (entry : Entry s) :
    AllGranted s (bodyRetirement s (decideUpdate (oldEntries s) (input s).key)) := by
  unfold bodyRetirement scanRetirement
  apply AllGranted.append
  · apply AllGranted.append (prepare_grant entry)
    apply table_grant entry
    · simpa only [List.length_map, Nat.zero_add,
        show (oldEntries s).length = count s from entries_count _ _ _] using entry.countBound
    · intro k hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      exact (entry.slotsValid e he).2.1
  rw [outcome_native]
  by_cases same : matched s = true
  · rw [if_pos same]
    exact place_grant entry (Nat.lt_of_lt_of_le (chosen_found same) entry.countBound)
  · rw [if_neg same]
    by_cases room : count s < capacity
    · rw [if_pos room]
      simp only [List.append_assoc]
      refine .append ?_ (.append (.cons (marked_grant entry 55)
        (.cons (write_grant entry 56 (by simp [writeRegions]) (count_span entry)) (.nil s))) ?_)
      · unfold reserveRetirement
        split
        · exact marked_list_grant entry _
        · exact .append (marked_list_grant entry _) (shift_grant entry _ _ room (Nat.sub_le ..))
      · exact place_grant entry (Nat.lt_of_le_of_lt (chosen_bound s) room)
    · rw [if_neg room]
      change AllGranted s (if chosen s = count s then [38,39].map (marked s) else [41,42].map (marked s))
      split <;> exact marked_list_grant entry _

end Discv5.EntrySet.ARM64
