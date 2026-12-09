import Proofs.Discv5CandidateInsertX86_64GrantsShift

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem placeCopyGranted {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (ready : PlaceCall initial s index) (bound : index < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      PlaceReturned initial t index ∧ ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨t, trace, native, returned, _, _, _, events, shape, complete⟩ := placeCopy entry ready bound
  refine ⟨t, trace, native, returned, ?_⟩
  have source : ∀ p, (⟨node initial, 104⟩ : Region).Contains p →
      (lookupLoan initial).Contains p ∨ (nodeLoan initial).Contains p := by
    intro p inside
    exact Or.inr inside
  have op : instructionAt 54 = ⟨.call (.rel (-11455#64)), 5⟩ := by decide +kernel
  have safe := copy_trace_granted entry (placeCopyArgs entry ready bound) (-11455#64)
    op (place_copy_target initial.rip) (placeCopyResume initial) source complete
  rw [shape]
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rest
  · exact call_event_granted entry 54 (by decide +kernel)
  · exact safe e rest

theorem installFinishGranted {a : Authority} {initial s : Cpu} {index : Nat}
    (entry : Entry a initial) (placed : PlaceReturned initial s index) (bound : index < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      t.rip = continuation initial ∧ ∀ e ∈ trace, EventGranted a initial e := by
  let cleared := writeWord s (slot initial index + 104#64) 0 (sitePC initial.rip 56)
  have clear := clearMetadata entry placed bound
  obtain ⟨counted, countReplay, countReady, countMem⟩ := prepareCount entry clear.2 placed.stackPtr placed.scratchReg placed.lookupReg
  have stored := storeCount entry countReady
  let written := writeWord counted (countAddress initial)
    (clampedWord (cleared.mem.readSize .q (countAddress initial))) (sitePC initial.rip 62)
  have p62 := stored.2.immAt (j := 63) entry .rax 1 5 rfl (by decide)
  have p63 := p62.2.jumpAt (j := 65) entry 2 rfl (by decide)
  have sp : (movePC written .rax (Value.trunc .d 1) (sitePC initial.rip 63)).regs.rsp =
      Discv5.Bucket.X86_64.spillAddress initial 7 := countReady.stackPtr
  obtain ⟨t, finishReplay, abi, frame, stable, result, memory⟩ := mutableFinish entry p63.2 sp
  refine ⟨t, _, (NativeTrace.ofReplay clear.1).append ((NativeTrace.ofReplay countReplay).append
    ((NativeTrace.ofReplay stored.1).append ((NativeTrace.ofReplay p62.1).append
      ((NativeTrace.ofReplay p63.1).append (NativeTrace.ofReplay finishReplay))))), abi.1, ?_⟩
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with clearMem | countMem | storeMem | p62Mem | p63Mem | finishMem
  · subst e
    exact table_write_granted entry 55 _ (slot_metadata_table entry bound)
  · exact count_trace_granted entry e countMem
  · subst e
    exact table_write_granted entry 61 _ (count_word_table entry)
  · subst e; exact plain_event_granted entry 62
  · subst e; exact plain_event_granted entry 63
  · exact finish_trace_granted entry e finishMem

end Discv5.CandidateInsert.X86_64
