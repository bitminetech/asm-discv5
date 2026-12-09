import Proofs.Discv5CandidateInsertX86_64ShiftMemory

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem shiftStep {a : Authority} {initial s : Cpu} {index next : Nat}
    (entry : Entry a initial) (ready : MutableShiftReady initial s index next)
    (inside : index < capacity) (bound : next < capacity) (more : index < next) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      MutableShiftReady initial t index (next - 1) ∧
      Discv5.Copy.X86_64.readBytes t.mem (slot initial next) 112 =
        Discv5.Copy.X86_64.readBytes s.mem (slot initial (next - 1)) 112 ∧
      (∀ i, i < capacity → i ≠ next →
        Discv5.Copy.X86_64.readBytes t.mem (slot initial i) 112 =
        Discv5.Copy.X86_64.readBytes s.mem (slot initial i) 112) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨slot initial next, 112⟩ : Region).Contains p → t.mem.read p = s.mem.read p) ∧ trace.length = 125 := by
  have positive : 0 < next := by omega
  obtain ⟨check, checkTrace, checkCursor, checkRegs, checkMem⟩ := mutableShiftCheck entry ready inside bound
  have checkCursor' : MutableCursor initial 42 check := by simpa [show ¬ next ≤ index by omega] using checkCursor
  obtain ⟨args, argsTrace, call, argsMem⟩ := shiftArguments entry checkCursor'
    (by rw [checkRegs]; exact ready.stackPtr) (by rw [checkRegs]; exact ready.scratchReg)
    (by rw [checkRegs]; exact ready.lookupReg) (by rw [checkRegs]; exact ready.nodeReg)
    (by rw [checkRegs]; exact ready.shiftReg) (by rw [checkRegs]; exact ready.indexReg) positive bound
  obtain ⟨after, copyTrace, copyRun, returned, values, outside, pointwise, copyLength⟩ := shiftCopyTable entry call positive bound
  have back := returned.cursor.jumpAt (j := 40) entry (-33) rfl (by decide)
  refine ⟨_, _, ((NativeTrace.ofReplay checkTrace).append (NativeTrace.ofReplay argsTrace)).append
      (copyRun.append (NativeTrace.ofReplay back.1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨back.2, returned.stackPtr, returned.scratchReg, returned.lookupReg, returned.nodeReg, returned.shiftReg, returned.indexReg⟩
  · simpa only [argsMem, checkMem] using values
  · intro i hi neq
    simpa only [argsMem, checkMem] using outside i hi neq
  · intro p offStack offSlot
    simpa only [argsMem, checkMem] using pointwise p offStack offSlot
  · simp [shiftCheckTrace, shiftArgumentsTrace, copyLength]

end Discv5.CandidateInsert.X86_64
