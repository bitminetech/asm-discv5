import Proofs.Discv5CandidateInsertRISCV64Commit

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem binary_congr {α β γ : Type} (f : α → β → γ) {a c : α} {b d : β}
    (left : a = c) (right : b = d) : f a b = f c d := by
  cases left
  cases right
  rfl

theorem readNode_congr {m n : LinuxMapping} {a b : Address}
    (same : ∀ j < 104, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (b + BitVec.ofNat 64 j)) :
    readNode m a = readNode n b := by
  unfold readNode
  apply binary_congr Node.mk
  · exact identifier_bytes.mpr (fun j fits => same j (by omega))
  · apply List.map_congr_left
    intro j fits
    have fit := List.mem_range.mp fits
    rw [show 32#64 = BitVec.ofNat 64 32 from rfl, address_offset, address_offset]
    exact same (32+j) (by omega)

theorem readSlot_congr {p : Placement} {s t u : Machine} {i j : Nat}
    (same : ∀ k < 112, slotByte p s t i k = slotByte p s u j k) :
    readSlot p s t i = readSlot p s u j := by
  unfold readSlot
  apply binary_congr Candidate.mk
  · exact readNode_congr (fun k fits => same k (by omega))
  · have generic : ∀ n ≤ 8, ∀ offset, offset + n ≤ 112 →
        mappedBytes (view p t) (slot s i + BitVec.ofNat 64 offset) n =
          mappedBytes (view p u) (slot s j + BitVec.ofNat 64 offset) n := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro _ off fits
        have now := same off (by omega)
        change (view p t).byteAt (slot s i + BitVec.ofNat 64 off) =
          (view p u).byteAt (slot s j + BitVec.ofNat 64 off) at now
        have rest := ih (by omega) (off+1) (by omega)
        cases n with
        | zero => exact now
        | succ n =>
          change (mappedBytes (view p t) (slot s i + BitVec.ofNat 64 off + 1#64) (n+1) ++
            (view p t).byteAt (slot s i + BitVec.ofNat 64 off)) =
            (mappedBytes (view p u) (slot s j + BitVec.ofNat 64 off + 1#64) (n+1) ++
            (view p u).byteAt (slot s j + BitVec.ofNat 64 off))
          rw [show 1#64 = BitVec.ofNat 64 1 by rfl, address_offset, address_offset, rest, now]
    exact generic 8 (by decide) 104 (by decide)

theorem state_region_in_slot {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) {i : Nat} (fit : i < capacity)
    (inside : (⟨slot s i + 104#64,8⟩ : Region).Contains a) :
    (⟨slot s i,112⟩ : Region).Contains a := by
  have valid := slot_valid entry fit
  change (slot s i).toNat + 112 ≤ 2^64 at valid
  change (slot s i + 104#64).toNat ≤ a.toNat ∧ a.toNat < (slot s i + 104#64).toNat + 8 at inside
  rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)] at inside
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
  omega

theorem record_region_in_slot {s : Machine} {i : Nat} {a : Address}
    (inside : (⟨slot s i,104⟩ : Region).Contains a) : (⟨slot s i,112⟩ : Region).Contains a := by
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 104 at inside
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
  omega

private theorem record_before_state {p : Placement} {s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (fit : i < capacity) (record : j < 104) :
    ¬(⟨slot s i + 104#64,8⟩ : Region).Contains (slot s i + BitVec.ofNat 64 j) := by
  have valid := slot_valid entry fit
  change (slot s i).toNat + 112 ≤ 2^64 at valid
  intro hit
  change (slot s i + 104#64).toNat ≤ (slot s i + BitVec.ofNat 64 j).toNat ∧ _ at hit
  have index : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_add, show (104#64).toNat = 104 by rfl, index,
    Nat.mod_eq_of_lt (by omega : (slot s i).toNat + 104 < 2^64),
    Nat.mod_eq_of_lt (by omega : (slot s i).toNat + j < 2^64)] at hit
  omega

theorem shift_top_lt (p : Placement) (s : Machine) : shiftTop p s < capacity := by
  have h := Nat.min_le_right (count p s s) (capacity - 1)
  change min (count p s s) 15 ≤ 15 at h
  exact Nat.lt_succ_of_le h

theorem top_count (p : Placement) (s : Machine) : incrementedCount p s = shiftTop p s + 1 := by
  change min (count p s s+1) 16 = min (count p s s) 15 + 1
  by_cases below : count p s s ≤ 15
  · rw [Nat.min_eq_left (by omega : count p s s+1 ≤ 16), Nat.min_eq_left below]
  · rw [Nat.min_eq_right (by omega : 16 ≤ count p s s+1), Nat.min_eq_right (by omega : 15 ≤ count p s s)]

theorem active_length (p : Placement) (s t : Machine) : (active p s t).length = count p s t := by simp [active]
theorem active_read (p : Placement) (s t : Machine) (i : Nat) (inside : i < (active p s t).length) :
    (active p s t)[i] = readSlot p s t i := by
  change ((List.range (count p s t)).map (readSlot p s t))[i]'inside = readSlot p s t i
  simp only [List.getElem_map, List.getElem_range]

def replaceAt (p : Placement) (s : Machine) (index : Nat) : List Candidate :=
  ((active p s s).take index ++ (⟨readNode (view p s) (node s), 0⟩ :: (active p s s).drop index)).take capacity

theorem replaceAt_length (p : Placement) (s : Machine) (index : Nat) (counts : index ≤ count p s s) :
    (replaceAt p s index).length = incrementedCount p s := by
  simp only [replaceAt, incrementedCount, List.length_take, List.length_append, List.length_cons, List.length_drop,
    active_length, Nat.min_eq_left counts]
  rw [show index + (count p s s - index + 1) = count p s s + 1 by omega, Nat.min_comm]

theorem replaceAt_slot (p : Placement) (s : Machine) (index j : Nat) (counts : index ≤ count p s s)
    (inside : j < (replaceAt p s index).length) :
    (replaceAt p s index)[j] =
      if j < index then readSlot p s s j else if j = index then ⟨readNode (view p s) (node s), 0⟩
        else readSlot p s s (j - 1) := by
  unfold replaceAt at inside ⊢
  rw [List.getElem_take]
  have front : ((active p s s).take index).length = index := by
    rw [List.length_take, active_length, Nat.min_eq_left counts]
  by_cases earlier : j < index
  · have valid : j < ((active p s s).take index).length := by rwa [front]
    rw [List.getElem_append_left valid, List.getElem_take, active_read, if_pos earlier]
  · have later : ((active p s s).take index).length ≤ j := by rw [front]; omega
    rw [List.getElem_append_right later, if_neg earlier]
    by_cases same : j = index
    · have first : j - ((active p s s).take index).length = 0 := by rw [front, same]; omega
      simp only [first, List.getElem_cons_zero, if_pos same]
    · have offset : j - ((active p s s).take index).length = (j - index - 1)+1 := by rw [front]; omega
      have source : index + (j - index - 1) = j - 1 := by omega
      simp only [offset, List.getElem_cons_succ, List.getElem_drop, source, active_read, if_neg same]

theorem success_path {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i (shiftTop p s) t)
    (table : KnownTable p s t) (within : i ≤ count p s s) (fit : i < capacity) :
    ∃ trace final, Replay base (link s) t trace final ∧ Frame p s final ∧
      final.regs.get? .PC = some (link s) ∧ final.regs.get? .x10 = some 1 ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ j < 13, savedGpr final j = savedGpr s j) ∧
      active p s final = replaceAt p s i := by
  have top : i ≤ shiftTop p s := Nat.le_min.mpr ⟨within, by
    change i < 16 at fit
    change i ≤ 15
    omega⟩
  obtain ⟨shiftTrace, u, shifted, atInstall, shift⟩ := shift_loop entry checked start top (shift_top_lt p s)
  obtain ⟨copyTrace, v, installed, atClear, newNode, copyFrame⟩ := install_copy entry checked atInstall fit
  obtain ⟨clearTrace, w, cleared, atCommit, zero, clearFrame⟩ := clear_slot_state entry atClear fit
  have data : mappedBytes (view p w) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) := by
    rw [← count_word entry table]
    apply mappedBytes_congr_at
    intro j fits
    let a := countAddress s + BitVec.ofNat 64 j
    have here : (⟨countAddress s,8⟩ : Region).Contains a := by
      apply offset_in_region _ fits
      have valid := table_valid entry
      change (countAddress s).toNat + 1800 ≤ 2^64 at valid
      change (countAddress s).toNat + 8 ≤ 2^64
      omega
    have grant : Readable p s a := .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry j fits)))))
    have memory := (clearFrame a (fun hit => table_count_separate entry fit a here (state_region_in_slot entry fit hit)) (.inl grant)).trans
      ((copyFrame a (fun hit => table_count_separate entry fit a here (record_region_in_slot hit)) (.inl grant)).trans
        (shift.outside a (fun k _ upper hit =>
          table_count_separate entry (Nat.lt_of_le_of_lt upper (shift_top_lt p s)) a here hit) (.inl grant)))
    exact congrArg (fun val : Option (BitVec 8) => val.getD 0) memory
  obtain ⟨commitTrace, final, committed, frame, pc, success, sp, saved, countFinal, commitFrame⟩ :=
    commit_count entry atCommit data
  refine ⟨_, final, ((shifted.append installed).append cleared).append committed, frame, pc, success, sp, saved, ?_⟩
  apply List.ext_getElem (by rw [active_length, countFinal, replaceAt_length p s i within])
  intro j live listed
  rw [active_read p s final j live, replaceAt_slot p s i j within listed]
  have present : j < incrementedCount p s := by
    have h : j < (active p s final).length := live
    rwa [active_length, countFinal] at h
  have bound : j < capacity := Nat.lt_of_lt_of_le present (Nat.min_le_right _ _)
  have upper : j ≤ shiftTop p s := by
    rw [top_count] at present
    omega
  have readFrom (k : Nat) (valid : k < 112) :
      Readable p s (slot s j + BitVec.ofNat 64 k) :=
    .inr (.inr (.inr (.inl (table_within_lookup entry
      (slot_in_table entry bound (offset_in_region (slot_valid entry bound) valid))))))
  have finalBytes (k : Nat) (valid : k < 112) : slotByte p s final j k = slotByte p s w j k := by
    apply slotByte_mem
    exact commitFrame _ (fun hit => table_count_separate entry bound _ hit
      (offset_in_region (slot_valid entry bound) valid)) (.inl (readFrom k valid))
  by_cases hit : j = i
  · subst j
    rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
    unfold readSlot
    apply binary_congr Candidate.mk
    · apply readNode_congr
      intro k fits
      change slotByte p s final i k = _
      rw [finalBytes k (by omega)]
      have clearSame := clearFrame (slot s i + BitVec.ofNat 64 k) (record_before_state entry fit fits)
        (.inl (readFrom k (by omega)))
      have val : slotByte p s w i k = slotByte p s v i k := slotByte_mem clearSame
      rw [val]
      have exactNode := newNode k fits
      change slotByte p s v i k = _ at exactNode
      rw [exactNode]
      have ins : (nodeLoan s).Contains (node s + BitVec.ofNat 64 k) := offset_in_region entry.nodeValid fits
      exact atInstall.cursor.frame.inputByte entry (.inr (.inr (.inl ins)))
        (fun writes => (entry.stableSeparate _ writes).2.2 ins)
    · calc
        _ = mappedBytes (view p w) (slot s i + 104#64) 8 := by
          apply mappedBytes_congr_at
          intro k fits
          rw [show 104#64 = BitVec.ofNat 64 104 from rfl, address_offset]
          exact finalBytes (104+k) (by omega)
        _ = 0 := zero
  · have remain (k : Nat) (valid : k < 112) : slotByte p s final j k = slotByte p s u j k := by
      rw [finalBytes k valid]
      have ins : (⟨slot s j,112⟩ : Region).Contains (slot s j + BitVec.ofNat 64 k) :=
        offset_in_region (slot_valid entry bound) valid
      apply slotByte_mem
      exact (clearFrame _ (fun there => slot_disjoint entry fit bound (Ne.symm hit) _
        (state_region_in_slot entry fit there) ins) (.inl (readFrom k valid))).trans
        (copyFrame _ (fun there => slot_disjoint entry fit bound (Ne.symm hit) _
          (record_region_in_slot there) ins) (.inl (readFrom k valid)))
    by_cases early : j < i
    · rw [if_pos early]
      apply readSlot_congr
      intro k valid
      rw [remain k valid, shift.slots j bound k valid, if_neg (by omega)]
      exact table _ (table_within_lookup entry
        (slot_in_table entry bound (offset_in_region (slot_valid entry bound) valid)))
    · rw [if_neg early, if_neg hit]
      apply readSlot_congr
      intro k valid
      rw [remain k valid, shift.slots j bound k valid, if_pos ⟨by omega, upper⟩]
      have prevFit : j - 1 < capacity := by omega
      exact table _ (table_within_lookup entry
        (slot_in_table entry prevFit (offset_in_region (slot_valid entry prevFit) valid)))


theorem success_path_bound {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i (shiftTop p s) t)
    (table : KnownTable p s t) (within : i ≤ count p s s) (fit : i < capacity) :
    ∃ trace final, Replay base (link s) t trace final ∧ Frame p s final ∧
      final.regs.get? .PC = some (link s) ∧ final.regs.get? .x10 = some 1 ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ j < 13, savedGpr final j = savedGpr s j) ∧
      trace.length ≤ 13500 := by
  have top : i ≤ shiftTop p s := Nat.le_min.mpr ⟨within, by
    change i < 16 at fit
    change i ≤ 15
    omega⟩
  obtain ⟨shiftTrace, u, shifted, atInstall, shift, shiftLength⟩ := shift_loop_count entry checked start top (shift_top_lt p s)
  obtain ⟨copyTrace, v, installed, atClear, newNode, copyFrame, copyLength⟩ := install_copy_count entry checked atInstall fit
  obtain ⟨clearTrace, w, cleared, atCommit, zero, clearFrame, clearLength⟩ := clear_slot_state_count entry atClear fit
  have data : mappedBytes (view p w) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) := by
    rw [← count_word entry table]
    apply mappedBytes_congr_at
    intro j fits
    let a := countAddress s + BitVec.ofNat 64 j
    have here : (⟨countAddress s,8⟩ : Region).Contains a := by
      apply offset_in_region _ fits
      have valid := table_valid entry
      change (countAddress s).toNat + 1800 ≤ 2^64 at valid
      change (countAddress s).toNat + 8 ≤ 2^64
      omega
    have grant : Readable p s a := .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry j fits)))))
    have memory := (clearFrame a (fun hit => table_count_separate entry fit a here (state_region_in_slot entry fit hit)) (.inl grant)).trans
      ((copyFrame a (fun hit => table_count_separate entry fit a here (record_region_in_slot hit)) (.inl grant)).trans
        (shift.outside a (fun k _ upper hit =>
          table_count_separate entry (Nat.lt_of_le_of_lt upper (shift_top_lt p s)) a here hit) (.inl grant)))
    exact congrArg (fun val : Option (BitVec 8) => val.getD 0) memory
  obtain ⟨commitTrace, final, committed, frame, pc, success, sp, saved, countFinal, commitFrame, commitBound⟩ :=
    commit_count_bound entry atCommit data
  refine ⟨_, final, ((shifted.append installed).append cleared).append committed, frame, pc, success, sp, saved, ?_⟩
  simp only [List.length_append, shiftLength, copyLength, clearLength]
  have limit := shift_top_lt p s
  change shiftTop p s < 16 at limit
  omega

end Discv5.CandidateInsert.RISCV64
