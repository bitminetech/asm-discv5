import Proofs.Discv5CandidateInsertX86_64GrantsScan

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem shiftCopyGranted {a : Authority} {initial s : Cpu} {index next : Nat} (entry : Entry a initial)
    (ready : ShiftCall initial s index next) (positive : 0 < next) (bound : next < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      ShiftReturned initial t index next ∧ ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨t, trace, native, returned, _, _, _, events, shape, complete⟩ := shiftCopy entry ready positive bound
  refine ⟨t, trace, native, returned, ?_⟩
  have source : ∀ p, (⟨slot initial (next - 1), 112⟩ : Region).Contains p →
      (lookupLoan initial).Contains p ∨ (nodeLoan initial).Contains p := by
    intro p inside
    exact Or.inl (table_in_lookup entry (slotExtentTable entry (by omega) (by decide : 112 ≤ 112) inside))
  have op : instructionAt 47 = ⟨.call (.rel (-11428#64)), 5⟩ := by decide +kernel
  have safe := copy_trace_granted entry (shiftCopyArgs entry ready positive bound) (-11428#64)
    op (shift_copy_target initial.rip) (shiftCopyResume initial) source complete
  rw [shape]
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rest
  · exact call_event_granted entry 47 (by decide +kernel)
  · exact safe e rest

theorem shiftRunGranted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (index : Nat) (inside : index < capacity) (next : Nat) (bound : next < capacity)
    (ordered : index ≤ next) {s : Cpu} (ready : MutableShiftReady initial s index next) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧ ShiftDone initial t index ∧
      ∀ e ∈ trace, EventGranted a initial e := by
  induction next generalizing s with
  | zero =>
    have equal : index = 0 := by omega
    obtain ⟨t, run, cursor, regs, mem⟩ := mutableShiftCheck entry ready inside bound
    have cursor' : MutableCursor initial 49 t := by simpa [equal] using cursor
    refine ⟨t, _, NativeTrace.ofReplay run, ⟨cursor', ?_, ?_, ?_, ?_, ?_⟩,
      (plain_traces_granted entry).2.2.2.2.2.2.2.2.2.1⟩
    all_goals rw [regs]
    all_goals first | exact ready.stackPtr | exact ready.scratchReg | exact ready.lookupReg | exact ready.nodeReg | exact ready.indexReg
  | succ n ih =>
    by_cases equal : index = n + 1
    · obtain ⟨t, run, cursor, regs, mem⟩ := mutableShiftCheck entry ready inside bound
      have cursor' : MutableCursor initial 49 t := by simpa [equal] using cursor
      refine ⟨t, _, NativeTrace.ofReplay run, ⟨cursor', ?_, ?_, ?_, ?_, ?_⟩,
        (plain_traces_granted entry).2.2.2.2.2.2.2.2.2.1⟩
      all_goals rw [regs]
      all_goals first | exact ready.stackPtr | exact ready.scratchReg | exact ready.lookupReg | exact ready.nodeReg | exact ready.indexReg
    · have more : index < n + 1 := by omega
      have positive : 0 < n + 1 := by omega
      obtain ⟨check, checkTrace, checkCursor, checkRegs, checkMem⟩ := mutableShiftCheck entry ready inside bound
      have checkCursor' : MutableCursor initial 42 check := by simpa [show ¬ n + 1 ≤ index by omega] using checkCursor
      obtain ⟨args, argsTrace, call, argsMem⟩ := shiftArguments entry checkCursor'
        (by rw [checkRegs]; exact ready.stackPtr) (by rw [checkRegs]; exact ready.scratchReg)
        (by rw [checkRegs]; exact ready.lookupReg) (by rw [checkRegs]; exact ready.nodeReg)
        (by rw [checkRegs]; exact ready.shiftReg) (by rw [checkRegs]; exact ready.indexReg) positive bound
      obtain ⟨after, copyTrace, copyRun, returned, copySafe⟩ := shiftCopyGranted entry call positive bound
      have back := returned.cursor.jumpAt (j := 40) entry (-33) rfl (by decide)
      have nextReady : MutableShiftReady initial (after.setRip (sitePC initial.rip 40)) index n := by
        refine ⟨back.2, returned.stackPtr, returned.scratchReg, returned.lookupReg, returned.nodeReg, ?_, returned.indexReg⟩
        simpa using returned.shiftReg
      obtain ⟨t, restTrace, rest, done, safe⟩ := ih (by omega) (by omega) nextReady
      refine ⟨t, _, (((NativeTrace.ofReplay checkTrace).append (NativeTrace.ofReplay argsTrace)).append
        (copyRun.append (NativeTrace.ofReplay back.1))).append rest, done, ?_⟩
      intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with ((checkMem | argsMem) | copyMem | backMem) | restMem
      · exact (plain_traces_granted entry).2.2.2.2.2.2.2.2.2.1 e checkMem
      · exact (plain_traces_granted entry).2.2.2.2.2.2.2.2.2.2.1 e argsMem
      · exact copySafe e copyMem
      · subst e; exact plain_event_granted entry 48
      · exact safe e restMem

end Discv5.CandidateInsert.X86_64
