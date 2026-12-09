import Proofs.Discv5CandidateInsertRISCV64Success

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem active_unchanged {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (table : KnownTable p s t) : active p s t = active p s s := by
  have counts : count p s t = count p s s := by
    rw [count, count_word entry table, bitvec_count entry]
  apply List.ext_getElem (by rw [active_length, active_length, counts])
  intro j current original
  rw [active_read _ _ _ _ current, active_read _ _ _ _ original]
  have fits : j < capacity := Nat.lt_of_lt_of_le (by simpa only [active_length] using original) entry.countLimit
  apply readSlot_congr
  intro k byteFits
  exact table _ (table_within_lookup entry
    (slot_in_table entry fits (Discv5.RISCV64.LinkedFetch.offset_in_region (slot_valid entry fits) byteFits)))

theorem native_reference {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace final, Replay base (link s) s trace final ∧ Frame p s final ∧
      final.regs.get? .PC = some (link s) ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr final i = savedGpr s i) ∧
      final.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s final = (result p s).2 := by
  let isSelf := identifier (view p s) (localId p s) = identifier (view p s) (node s)
  let isKnown := alreadyKnown (readNode (view p s) (node s)) (active p s s)
  let index := remainingPosition p s 0 (count p s s)
  have indexPure : index = position (identifier (view p s) (lookup s))
      (readNode (view p s) (node s)) (active p s s) := position_model p s
  by_cases same : isSelf
  · obtain ⟨trace, final, run, frame, pc, value, sp, saved, mem⟩ := reject_local entry checked same
    have ref : result p s = (false, active p s s) := by
      unfold result reference
      dsimp [readNode]
      rw [show identifier (view p s) (localId p s) = identifier (view p s) (node s) from same]
      simp
    exact ⟨trace, final, run, frame, pc, sp, saved,
      by simpa [ref] using value, by rw [ref]; exact active_unchanged entry (fun _ => lookup_byte_before_find entry mem)⟩
  by_cases known : isKnown = true
  · obtain ⟨trace, final, run, frame, pc, value, sp, saved, table⟩ := reject_duplicate entry checked same known
    have ref : result p s = (false, active p s s) := by
      unfold result reference
      rw [← indexPure]
      change (if ((identifier (view p s) (node s) == identifier (view p s) (localId p s)) || isKnown)
          || decide (capacity ≤ index) then _ else _) = _
      simp [known]
    exact ⟨trace, final, run, frame, pc, sp, saved, by simpa [ref] using value,
      by rw [ref]; exact active_unchanged entry table⟩
  have fresh : isKnown = false := by
    cases h : isKnown <;> simp_all
  obtain ⟨setupTrace, start, setup, cursor⟩ := scan_setup entry checked same fresh
  obtain ⟨scanTrace, ordered, scan, next⟩ := scan_order entry checked cursor (fuel := count p s s) (by omega)
  have bound : index ≤ count p s s := by
    rw [indexPure, ← active_length p s s]
    exact position_bound _ _ _
  obtain ⟨gateTrace, gated, gate, onward⟩ := capacity_gate entry next bound
  have notSelf : (identifier (view p s) (node s) == identifier (view p s) (localId p s)) = false := by
    apply beq_eq_false_iff_ne.mpr
    exact Ne.symm same
  by_cases permitted : index < capacity
  · rw [if_pos permitted] at onward
    obtain ⟨trace, final, native, frame, pc, value, sp, saved, recorded⟩ :=
      success_path entry checked onward.1 onward.2 bound permitted
    have ref : result p s = (true, replaceAt p s index) := by
      unfold result reference
      rw [← indexPure]
      change (if ((identifier (view p s) (node s) == identifier (view p s) (localId p s)) || isKnown)
          || decide (capacity ≤ index) then _ else _) = _
      simp [notSelf, fresh, Nat.not_le_of_lt permitted, replaceAt, ← indexPure]
    exact ⟨_, final, ((setup.append scan).append gate).append native, frame, pc, sp, saved,
      by simpa [ref] using value, by simpa [ref] using recorded⟩
  · rw [if_neg permitted] at onward
    obtain ⟨trace, final, native, frame, pc, value, sp, saved, mem⟩ := rejected_exit entry onward.1 onward.2.1
    have ref : result p s = (false, active p s s) := by
      unfold result reference
      rw [← indexPure]
      change (if ((identifier (view p s) (node s) == identifier (view p s) (localId p s)) || isKnown)
          || decide (capacity ≤ index) then _ else _) = _
      simp [notSelf, fresh, Nat.le_of_not_gt permitted]
    exact ⟨_, final, ((setup.append scan).append gate).append native, frame, pc, sp, saved,
      by simpa [ref] using value, by rw [ref]; exact active_unchanged entry (onward.2.2.same mem)⟩


theorem native_bounded_witness {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace final, Replay base (link s) s trace final ∧
      final.regs.get? .PC = some (link s) ∧ trace.length ≤ 26000 := by
  let isSelf := identifier (view p s) (localId p s) = identifier (view p s) (node s)
  let isKnown := alreadyKnown (readNode (view p s) (node s)) (active p s s)
  let index := remainingPosition p s 0 (count p s s)
  by_cases same : isSelf
  · obtain ⟨trace, final, run, _, pc, _, _, _, _, bound⟩ := reject_local_bound entry checked same
    exact ⟨trace, final, run, pc, by omega⟩
  by_cases known : isKnown = true
  · obtain ⟨trace, final, run, _, pc, _, _, _, _, bound⟩ := reject_duplicate_bound entry checked same known
    exact ⟨trace, final, run, pc, by omega⟩
  have fresh : isKnown = false := by cases h : isKnown <;> simp_all
  obtain ⟨setupTrace, start, setup, cursor, setupBound⟩ := scan_setup_bound entry checked same fresh
  obtain ⟨scanTrace, ordered, scan, next, scanBound⟩ := scan_order_bound entry checked cursor (fuel := count p s s) (by omega)
  have indexPure : index = position (identifier (view p s) (lookup s))
      (readNode (view p s) (node s)) (active p s s) := position_model p s
  have within : index ≤ count p s s := by
    rw [indexPure, ← active_length p s s]
    exact position_bound _ _ _
  obtain ⟨gateTrace, gated, gate, onward, gateBound⟩ := capacity_gate_bound entry next within
  by_cases permitted : index < capacity
  · rw [if_pos permitted] at onward
    obtain ⟨trace, final, native, _, pc, _, _, _, nativeBound⟩ :=
      success_path_bound entry checked onward.1 onward.2 within permitted
    refine ⟨_, final, ((setup.append scan).append gate).append native, pc, ?_⟩
    simp only [List.length_append]
    have countBound := entry.countLimit
    change count p s s ≤ 16 at countBound
    omega
  · rw [if_neg permitted] at onward
    obtain ⟨trace, final, native, _, pc, _, _, _, _, nativeLength⟩ := rejected_exit_count entry onward.1 onward.2.1
    refine ⟨_, final, ((setup.append scan).append gate).append native, pc, ?_⟩
    simp only [List.length_append, nativeLength]
    have countBound := entry.countLimit
    change count p s s ≤ 16 at countBound
    omega

end Discv5.CandidateInsert.RISCV64
