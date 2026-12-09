import Proofs.Discv5CandidateInsertX86_64InstallFinish

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem insertRun {a : Authority} {initial s : Cpu} {index next : Nat}
    (entry : Entry a initial) (ready : MutableShiftReady initial s index next)
    (inside : index < capacity) (bound : next < capacity) (ordered : index ≤ next) :
    ∃ (shifted placed final : Cpu) (trace : List Access),
      NativeTrace initial.rip (continuation initial) s trace final ∧
      ABIFrame initial final ∧ MutableFrame initial final.mem ∧ ambient final = ambient initial ∧ final.regs.rax = 1#64 ∧
      (∀ i, i < capacity → Discv5.Copy.X86_64.readBytes shifted.mem (slot initial i) 112 =
        Discv5.Copy.X86_64.readBytes s.mem (slot initial (if index < i ∧ i ≤ next then i - 1 else i)) 112) ∧
      (∀ p, ¬(stack initial).Contains p → (∀ i, i < capacity → ¬(⟨slot initial i, 112⟩ : Region).Contains p) → shifted.mem.read p = s.mem.read p) ∧
      Discv5.Copy.X86_64.readBytes placed.mem (slot initial index) 104 =
        Discv5.Copy.X86_64.readBytes shifted.mem (node initial) 104 ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨slot initial index, 104⟩ : Region).Contains p → placed.mem.read p = shifted.mem.read p) ∧
      final.mem = committedMemory initial index placed.mem ∧ trace.length = 125 * (next - index) + 133 := by
  obtain ⟨shifted, shiftTrace, shiftNative, done, slots, frame, shiftLength⟩ := shiftRun entry index inside next bound ordered ready
  obtain ⟨args, argsReplay, call, argsMem⟩ := placeArguments entry done inside
  obtain ⟨placed, copyTrace, copyNative, returned, copied, outside, copyLength, _⟩ := placeCopy entry call inside
  obtain ⟨final, finishTrace, finishNative, abi, finalFrame, stable, result, finalMem, finishLength⟩ := installFinish entry returned inside
  refine ⟨shifted, placed, final, _, (shiftNative.append (NativeTrace.ofReplay argsReplay)).append
    (copyNative.append finishNative), abi, finalFrame, stable, result, slots, frame, ?_, ?_, finalMem, ?_⟩
  · simpa only [argsMem] using copied
  · intro p offStack offSlot
    rw [outside p offSlot, enteredCopy_outside entry (placeCopyArgs entry call inside) p offStack, argsMem]
  · simp only [List.length_append, shiftLength, copyLength, finishLength, placeArgumentsTrace, List.length_cons, List.length_nil]

end Discv5.CandidateInsert.X86_64
