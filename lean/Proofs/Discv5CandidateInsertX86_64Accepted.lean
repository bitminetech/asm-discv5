import Proofs.Discv5CandidateInsertX86_64Result
import Proofs.Discv5CandidateInsertX86_64Capacity

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

def insertionIndex (initial : Cpu) : Nat :=
  position (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial initial)

theorem accepted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64) (inside : insertionIndex initial < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ABIFrame initial t ∧ MutableFrame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 1#64 ∧
      active initial t = replaceAt initial (insertionIndex initial) := by
  have countBound : insertionIndex initial ≤ count initial := by
    have h := position_bound (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial initial)
    simpa [insertionIndex, active, count] using h
  have ordered : insertionIndex initial ≤ lastSlot initial := by
    unfold lastSlot
    apply Nat.le_min.mpr
    constructor
    · exact countBound
    · change insertionIndex initial < 16 at inside
      change insertionIndex initial ≤ 15
      omega
  obtain ⟨scanned, firstTrace, first, scan⟩ := scanFromEntry entry different absent
  have scan' : ScanState initial scanned 35 (insertionIndex initial) := scan
  obtain ⟨guarded, guard, edge⟩ := capacityGuard entry scan' (position_limit entry)
  rw [if_pos inside] at edge
  obtain ⟨shifted, setup, ready⟩ := shiftSetup entry edge
  obtain ⟨t, tail, run, abi, frame, stable, result, countSame, slots, _⟩ := insertOutcome entry ready inside ordered
  refine ⟨t, _, first.append ((NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append run)),
    abi, frame, stable, result, ?_⟩
  exact outcome_active countBound countSame slots

end Discv5.CandidateInsert.X86_64
