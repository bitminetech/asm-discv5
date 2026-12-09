import Proofs.Discv5EntrySetX86_64Grant

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem covers {r : Region} (valid : r.Valid) {off width : Nat}
    (fit : off+width ≤ r.size) : Span r (r.base+BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in valid (by omega)

private theorem slot_covers {g : Grants} {s : Cpu} (entry : Entry g s) {i off width : Nat}
    (slot : i < capacity) (fit : off+width ≤ slotSize) (start : off < slotSize) :
    Span (table s) (slotAddress s i+BitVec.ofNat 64 off) width := by
  have valid := slot_valid entry slot fit start
  have subset := slot_subset entry slot fit start
  intro k hk
  apply subset
  rw [← slot_base_eq]
  exact offset_in valid hk

private theorem key_grant {g : Grants} {s : Cpu} (entry : Entry g s) {a b : Address}
    (l r : List UInt8) (i n : Nat) (fits : i+n ≤ min l.length r.length)
    (left : ∀ j < l.length, Span (table s) (a+BitVec.ofNat 64 j) 1)
    (right : ∀ j < r.length, Span (keyLoan s) (b+BitVec.ofNat 64 j) 1) :
    AllGranted g s (keyRetirement s.rip a b l r i n) := by
  induction n generalizing i with
  | zero => unfold keyRetirement; split <;> exact marked_list_grant entry _
  | succ n ih =>
    simp only [keyRetirement,List.append_assoc]
    apply AllGranted.append (marked_list_grant entry _)
    apply AllGranted.append
    · exact .cons (by simpa using read_grant entry 26 (by simp [readRegions]) (left i (by omega)))
        (.cons (by simpa using read_grant entry 27 (by simp [readRegions]) (right i (by omega)))
        (.cons (marked_grant entry 28) (.cons (marked_grant entry 29) (.nil g s))))
    · apply AllGranted.append
      · split
        · exact .nil g s
        · exact .cons (marked_grant entry 30) (.nil g s)
      · split
        · exact .append (.cons (marked_grant entry 31) (.cons (marked_grant entry 32) (.nil g s)))
            (ih (i+1) (by omega))
        · exact .nil g s

private theorem scan_grant {g : Grants} {s : Cpu} (entry : Entry g s)
    (es : List Discv5.EntrySet.Entry) (i : Nat) (bounds : i+es.length ≤ capacity)
    (old : ∀ e ∈ es, e.Valid) : AllGranted g s (scanRetirement s (input s).key i es) := by
  induction es generalizing i with
  | nil =>
    have span : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
    exact .cons (by simpa using read_grant entry 15 (by simp [readRegions]) span)
      (.cons (marked_grant entry 16) (.nil g s))
  | cons e es ih =>
    have slot : i < capacity := by simp only [List.length_cons] at bounds; omega
    have ws : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
    have tag : Span (table s) (slotAddress s i) 1 := by
      simpa using slot_covers entry (off:=0) (width:=1) slot (by decide) (by decide)
    simp only [scanRetirement,List.append_assoc]
    apply AllGranted.append
      (.cons (by simpa using read_grant entry 15 (by simp [readRegions]) ws)
      (.cons (marked_grant entry 16) (.cons (marked_grant entry 17) (.cons (marked_grant entry 18)
      (.cons (by simpa using read_grant entry 19 (by simp [readRegions]) tag)
      (.cons (marked_grant entry 20) (.cons (marked_grant entry 21) (.nil g s))))))))
    apply AllGranted.append
    · apply key_grant entry _ _ _ _ (by simp)
      · intro j hj
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        have valid := old e (List.mem_cons_self ..)
        have len := valid.2.1
        change e.key.length ≤ 16 at len
        exact slot_covers entry slot (by change 8+j+1 ≤ 96; omega) (by change 8+j < 96; omega)
      · intro j hj
        have length : (input s).key.length = (keyLoan s).size := by simp [input,byteList]
        exact covers (entry.readValid (keyLoan s) (by simp [readRegions])) (by omega)
    · split
      · exact .append (.cons (marked_grant entry 35) (.cons (marked_grant entry 36) (.nil g s)))
          (ih (i+1) (by simp only [List.length_cons] at bounds; omega)
            (fun x h => old x (List.mem_cons_of_mem _ h)))
      · exact .nil g s

private theorem saved_span {g : Grants} {s : Cpu} (entry : Entry g s) {i : Nat} (fit : i < 6) :
    Span (stack s) (saveAddress s i) 8 := fun _ h => sp_saved entry fit h

private theorem save_grant {g : Grants} {s : Cpu} (entry : Entry g s) : AllGranted g s (saveTrace s 6) := by
  intro e seen
  simp only [saveTrace,List.mem_map,List.mem_range] at seen
  obtain ⟨i,fit,rfl⟩ := seen
  let site : Site := ⟨i,by omega⟩
  have grant := write_grant entry site (by simp [writeRegions]) (saved_span entry fit)
  simpa [site,sitePC,instructionAt] using grant

private theorem restore_grant {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fit : n ≤ 6) :
    AllGranted g s (restoreTrace s n) := by
  induction n with
  | zero => exact .nil g s
  | succ n ih =>
    rw [restoreTrace]
    apply AllGranted.append (ih (by omega))
    have addr : restoreAddress s n = saveAddress s (5-n) := by
      unfold restoreAddress saveAddress
      congr 2
      omega
    have span : Span (stack s) (restoreAddress s n) 8 := by
      rw [addr]
      exact saved_span entry (by omega)
    exact .cons (read_grant entry (restoreSite n) (by simp [readRegions]) span) (.nil g s)

private theorem finish_grant {g : Grants} {s : Cpu} (entry : Entry g s) : AllGranted g s (finishTrace s) := by
  have link : Span (returnSlot s) s.regs.rsp 8 := by
    intro i hi
    exact offset_in (entry.readValid (returnSlot s) (by simp [readRegions])) hi
  unfold finishTrace
  exact .cons (marked_grant entry 73) (.append (restore_grant entry 6 (by decide))
      (.cons (by simpa using read_grant entry 80 (by simp [readRegions]) link) (.nil g s)))

private theorem search_grant {g : Grants} {s : Cpu} (entry : Entry g s) :
    AllGranted g s (entrySearchEvents s) := by
  have ws : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
  have countSpan : Span (table s) (countAddress s) 8 := by
    intro i hi
    exact offset_in (entry.readValid (table s) (by simp [readRegions])) (by change i < 8+capacity*slotSize; omega)
  have scanned : AllGranted g s (scanRetirement s (input s).key 0 (oldEntries s)) :=
    scan_grant entry _ 0 (by simpa only [Nat.zero_add,show (oldEntries s).length = count s from entries_count _ _ _] using entry.countBound) entry.validSlots
  have front : AllGranted g s (prologueEvents s) := by
    unfold prologueEvents
    apply AllGranted.append
    · apply AllGranted.append (save_grant entry)
      exact .cons (marked_grant entry 6) (.nil g s)
    · exact marked_list_grant entry _
  have load : AllGranted g s (searchEvents s) := by
    unfold searchEvents
    exact .cons (by simpa using read_grant entry 12 (by simp [readRegions]) countSpan)
      (.cons (by simpa using write_grant entry 13 (by simp [writeRegions]) ws)
        (.cons (marked_grant entry 14) (.nil g s)))
  exact AllGranted.append (AllGranted.append front load) scanned

private theorem shift_grant {g : Grants} {s : Cpu} (entry : Entry g s) (top n : Nat)
    (fit : top < capacity) (lower : n ≤ top) : AllGranted g s (shiftEvents s top n) := by
  have workspace : Span (stack s) (frame s+8#64) 8 := by simpa using workspace_span entry (off:=8) (by decide)
  have link : Span (stack s) (stack s).base 8 := by
    intro i hi
    exact offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change i < 80; omega)
  have gate : AllGranted g s (shiftGateEvents s) :=
    .cons (by simpa using read_grant entry 44 (by simp [readRegions]) workspace)
      (.cons (marked_grant entry 45) (.nil g s))
  induction n generalizing top with
  | zero => exact gate
  | succ n ih =>
    have source : Span (table s) (slotAddress s (top-1)) slotSize := by
      simpa using slot_covers entry (i:=top-1) (off:=0) (width:=slotSize) (by omega) (by simp) (by decide)
    have dest : Span (table s) (slotAddress s top) slotSize := by
      simpa using slot_covers entry (i:=top) (off:=0) (width:=slotSize) fit (by simp) (by decide)
    have copy : AllGranted g s (shiftCopyEvents s top) := by
      unfold shiftCopyEvents
      exact .append
        (.cons (by simpa using read_grant entry 46 (by simp [readRegions]) workspace)
        (.cons (marked_grant entry 47) (.cons (marked_grant entry 48) (.cons (marked_grant entry 49)
        (.cons (by simpa using write_grant entry 50 (by simp [writeRegions]) link) (.nil g s))))))
        (copy_grant entry (by simp [readRegions]) (by simp [writeRegions]) source dest link)
    have post : AllGranted g s [.caller ⟨sitePC s.rip 51,5,some (frame s+8#64,8),some (frame s+8#64,8)⟩,
      marked s.rip 52] :=
      .cons (by simpa using readwrite_grant entry 51 (by simp [readRegions]) (by simp [writeRegions]) workspace)
        (.cons (marked_grant entry 52) (.nil g s))
    change AllGranted g s (shiftNextEvents s top ++ shiftEvents s (top-1) n)
    exact .append (.append (.append gate copy) post) (ih _ (by omega) (by omega))

private theorem leaf_grant {g : Grants} {s : Cpu} (entry : Entry g s) {i : Nat} (fit : i < capacity) (key : Bool) :
    AllGranted g s (leafPayloadEvents s i key) := by
  have link : Span (stack s) (stack s).base 8 := by
    intro j hj
    exact offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change j < 80; omega)
  have region : inputRegion s key ∈ readRegions s := by cases key <;> simp [inputRegion,readRegions]
  have source : Span (inputRegion s key) (inputRegion s key).base (inputRegion s key).size := by
    intro j hj
    exact offset_in (entry.readValid _ region) hj
  have destination := payload_in_table entry fit key
  have call := copy_grant entry region (by simp [writeRegions]) source destination link
  unfold leafPayloadEvents
  apply AllGranted.append (marked_list_grant entry _)
  apply AllGranted.cons
  · cases key
    · simpa [payloadCall] using write_grant entry 69 (by simp [writeRegions]) link
    · simpa [payloadCall] using write_grant entry 64 (by simp [writeRegions]) link
  · exact call

private theorem install_grant {g : Grants} {s : Cpu} (entry : Entry g s) {i : Nat} (fit : i < capacity) :
    AllGranted g s (installEvents s i) := by
  have ws : Span (stack s) (frame s+16#64) 8 := by simpa using workspace_span entry (off:=16) (by decide)
  have tag : Span (table s) (slotAddress s i) 1 := by
    simpa using slot_covers entry (off:=0) (width:=1) fit (by decide) (by decide)
  have val : Span (table s) (slotAddress s i+1#64) 1 := by
    simpa using slot_covers entry (off:=1) (width:=1) fit (by decide) (by decide)
  have front : AllGranted g s (installPrefixEvents s i) := by
    unfold installPrefixEvents
    exact .cons (marked_grant entry 56) (.cons (marked_grant entry 57)
      (.cons (by simpa using write_grant entry 58 (by simp [writeRegions]) ws)
      (.cons (by simpa using write_grant entry 59 (by simp [writeRegions]) tag)
      (.cons (by simpa using write_grant entry 60 (by simp [writeRegions]) val) (.nil g s)))))
  have mid : AllGranted g s [.caller ⟨sitePC s.rip 65,5,some (frame s+16#64,8),none⟩] :=
    .cons (by simpa using read_grant entry 65 (by simp [readRegions]) ws) (.nil g s)
  have ender : AllGranted g s [marked s.rip 70,marked s.rip 71] :=
    .cons (marked_grant entry 70) (.cons (marked_grant entry 71) (.nil g s))
  unfold installEvents
  exact .append (.append (.append (.append front (leaf_grant entry fit true)) mid)
    (leaf_grant entry fit false)) ender

private theorem count_grant {g : Grants} {s : Cpu} (entry : Entry g s) : AllGranted g s (countEvents s) := by
  have ws : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
  have tableSpan : Span (table s) (countAddress s) 8 := by
    intro i hi
    exact offset_in (entry.readValid (table s) (by simp [readRegions])) (by change i < 8+capacity*slotSize; omega)
  unfold countEvents
  exact .cons (by simpa using readwrite_grant entry 53 (by simp [readRegions]) (by simp [writeRegions]) ws)
    (.cons (by simpa using read_grant entry 54 (by simp [readRegions]) ws)
    (.cons (by simpa using write_grant entry 55 (by simp [writeRegions]) tableSpan) (.nil g s)))

private theorem capacity_grant {g : Grants} {s : Cpu} (entry : Entry g s) (append : Bool) :
    AllGranted g s [.caller ⟨sitePC s.rip (capacitySite append),5,some (frame s,8),none⟩,
      marked s.rip (capacityBranch append)] := by
  have ws : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
  cases append
  · exact .cons (by simpa [capacitySite,capacityBranch] using read_grant entry 40 (by simp [readRegions]) ws)
      (.cons (marked_grant entry 41) (.nil g s))
  · exact .cons (by simpa [capacitySite,capacityBranch] using read_grant entry 37 (by simp [readRegions]) ws)
      (.cons (marked_grant entry 38) (.nil g s))

private theorem reserve_grant {g : Grants} {s : Cpu} (entry : Entry g s) (room : count s < capacity) :
    AllGranted g s (reserveEvents s) := by
  have ws : Span (stack s) (frame s) 8 := by simpa using workspace_span entry (off:=0) (by decide)
  have ws8 : Span (stack s) (frame s+8#64) 8 := by simpa using workspace_span entry (off:=8) (by decide)
  unfold reserveEvents
  apply AllGranted.append (capacity_grant entry _)
  split
  · exact .cons (marked_grant entry 39) (.nil g s)
  · exact .append (.cons (by simpa using read_grant entry 42 (by simp [readRegions]) ws)
      (.cons (by simpa using write_grant entry 43 (by simp [writeRegions]) ws8) (.nil g s)))
      (shift_grant entry _ _ room (by have h := selected_bound s; omega))

theorem execution_grant {g : Grants} {s : Cpu} (entry : Entry g s) : AllGranted g s (executionEvents s) := by
  unfold executionEvents
  split
  · rename_i same
    exact .append (.append (search_grant entry) (install_grant entry (selected_found entry same))) (finish_grant entry)
  · split
    · rename_i room
      exact .append (.append (.append (.append (search_grant entry) (reserve_grant entry room))
        (count_grant entry)) (install_grant entry (by have h := selected_bound s; omega))) (finish_grant entry)
    · let ap := decide ((scan (input s).key (oldEntries s)).1 = count s)
      have capacity : AllGranted g s [.caller ⟨sitePC s.rip (capacitySite ap),5,some (frame s,8),none⟩,
          marked s.rip (capacityBranch ap),marked s.rip 72] := by
        exact .append (capacity_grant entry _) (.cons (marked_grant entry 72) (.nil g s))
      exact .append (.append (search_grant entry) capacity) (finish_grant entry)

theorem every_run_granted {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (done : Completed s t events) :
    ∀ e ∈ events, Granted g s e := by
  rw [every_run_trace entry done]
  exact execution_grant entry

end Discv5.EntrySet.X86_64
