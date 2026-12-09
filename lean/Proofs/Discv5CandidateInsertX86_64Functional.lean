import Proofs.Discv5CandidateInsertX86_64Duplicate

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
open Discv5.Copy.X86_64 (readBytes)
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem frame_active {a : Authority} {initial final : Cpu} (entry : Entry a initial)
    (frame : Frame initial final.mem) : active initial final = active initial initial := by
  have countSame : final.mem.readSize .q (countAddress initial) = initial.mem.readSize .q (countAddress initial) := frame.countWord entry
  apply List.ext_getElem (by simp [active_length, countSame])
  intro j left right
  rw [active_read _ _ _ left, active_read _ _ _ right]
  change loadCandidate final.mem (slot initial j) = loadCandidate initial.mem (slot initial j)
  apply candidate_agreement
  apply readBytes_congr
  intro k hk
  have within : j < count initial := by simpa [active_length, count] using right
  have bound : j < capacity := Nat.lt_of_lt_of_le within entry.countLimit
  have point := offset_in (slotExtentValid entry bound (by decide : 112 ≤ 112)) hk
  exact frame.lookupByte entry _ (table_in_lookup entry (slotExtentTable entry bound (by decide : 112 ≤ 112) point))

theorem functional {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    ∃ (t : Cpu) (trace : List Access), NativeTrace initial.rip (continuation initial) initial trace t ∧
      ABIFrame initial t ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p → t.mem.read p = initial.mem.read p) ∧
      ambient t = ambient initial ∧
      t.regs.rax = (if (result initial).1 then 1#64 else 0#64) ∧ active initial t = (result initial).2 := by
  by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)
  · obtain ⟨t, trace, native, abi, frame, stable, value⟩ := localRejected entry same
    have ref : result initial = (false, active initial initial) := by
      simp [result, reference, readNode, same.symm]
    refine ⟨t, trace, native, abi, ?_, stable, ?_, ?_⟩
    · intro p offStack _; exact frame p offStack
    · simpa [ref] using value
    · simpa [ref] using frame_active entry frame
  · by_cases known : duplicate initial = true
    · have present : candidateResult initial ≠ 0#64 := (duplicate_result entry).2 known
      obtain ⟨t, trace, native, abi, frame, stable, value⟩ := duplicateFromEntry entry same present
      have ref : result initial = (false, active initial initial) := by
        simp [result, reference, duplicate] at known ⊢
        simp [same, Ne.symm same, known]
      refine ⟨t, trace, native, abi, ?_, stable, ?_, ?_⟩
      · intro p offStack _; exact frame p offStack
      · simpa [ref] using value
      · simpa [ref] using frame_active entry frame
    · have absent : candidateResult initial = 0#64 := by
        by_cases present : candidateResult initial = 0#64
        · exact present
        · exact False.elim (known ((duplicate_result entry).1 present))
      by_cases room : insertionIndex initial < capacity
      · obtain ⟨t, trace, native, abi, frame, stable, value, activeEq⟩ := accepted entry same absent room
        have ref : result initial = (true, replaceAt initial (insertionIndex initial)) := by
          simp [result, reference, duplicate, replaceAt, insertionIndex] at known ⊢
          simp [known]
          exact ⟨by simpa [readNode] using Ne.symm same, room⟩
        refine ⟨t, trace, native, abi, frame.outside, stable, ?_, ?_⟩
        · simpa [ref] using value
        · simpa [ref] using activeEq
      · have full : capacity ≤ position (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial initial) := by
          change ¬insertionIndex initial < capacity at room
          unfold insertionIndex at room
          omega
        obtain ⟨t, trace, native, abi, frame, stable, value⟩ := fullRejected entry same absent full
        have ref : result initial = (false, active initial initial) := by
          simp [result, reference, duplicate, insertionIndex] at known room ⊢
          simp [same, Ne.symm same, known, room]
        refine ⟨t, trace, native, abi, ?_, stable, ?_, ?_⟩
        · intro p offStack _; exact frame p offStack
        · simpa [ref] using value
        · simpa [ref] using frame_active entry frame

end Discv5.CandidateInsert.X86_64
