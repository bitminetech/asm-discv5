import Proofs.Discv5CandidateInsertX86_64GrantsFinish
import Proofs.Discv5CandidateInsertX86_64Accepted

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem accepted_trace_granted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64) (inside : insertionIndex initial < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ ∀ e ∈ trace, EventGranted a initial e := by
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
  have bound : lastSlot initial < capacity := by
    unfold lastSlot
    have h := Nat.min_le_right (count initial) (capacity - 1)
    unfold capacity Discv5.Reference.CandidateFind.capacity at *
    omega
  obtain ⟨scanned, firstTrace, first, scan, scanSafe⟩ := scanFromEntryGranted entry different absent
  have scan' : ScanState initial scanned 35 (insertionIndex initial) := scan
  obtain ⟨guarded, guard, edge⟩ := capacityGuard entry scan' (position_limit entry)
  rw [if_pos inside] at edge
  obtain ⟨shifted, setup, ready⟩ := shiftSetup entry edge
  obtain ⟨afterShift, shiftTrace, shiftNative, done, shiftSafe⟩ :=
    shiftRunGranted entry (insertionIndex initial) inside (lastSlot initial) bound ordered ready.mutable
  obtain ⟨args, argsReplay, call, argsMem⟩ := placeArguments entry done inside
  obtain ⟨placed, placeTrace, placeNative, placedState, placeSafe⟩ := placeCopyGranted entry call inside
  obtain ⟨t, finishTrace, finishNative, returned, finishSafe⟩ := installFinishGranted entry placedState inside
  refine ⟨t, _, first.append ((NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append
    (shiftNative.append ((NativeTrace.ofReplay argsReplay).append (placeNative.append finishNative))))), returned, ?_⟩
  intro e member
  simp only [List.mem_append] at member
  rcases member with scanMem | guardMem | setupMem | shiftMem | argsMember | placeMem | finishMem
  · exact scanSafe e scanMem
  · exact (plain_traces_granted entry).2.2.2.2.2.2.2.1 e guardMem
  · exact (plain_traces_granted entry).2.2.2.2.2.2.2.2.1 e setupMem
  · exact shiftSafe e shiftMem
  · exact (plain_traces_granted entry).2.2.2.2.2.2.2.2.2.2.2 e argsMember
  · exact placeSafe e placeMem
  · exact finishSafe e finishMem

theorem complete_trace_granted {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ ∀ e ∈ trace, EventGranted a initial e := by
  by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)
  · exact local_trace_granted entry same
  · by_cases present : candidateResult initial ≠ 0#64
    · exact duplicate_trace_granted entry same present
    · have absent : candidateResult initial = 0#64 := by simpa using present
      by_cases inside : insertionIndex initial < capacity
      · exact accepted_trace_granted entry same absent inside
      · apply full_trace_granted entry same absent
        change capacity ≤ insertionIndex initial
        omega

theorem universal_trace_granted {a : Authority} {initial t : Cpu} {trace : List Access}
    (entry : Entry a initial) (run : NativeTrace initial.rip (continuation initial) initial trace t)
    (returned : t.rip = continuation initial) : ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨u, path, witness, done, grants⟩ := complete_trace_granted entry
  obtain ⟨_, equal⟩ := run.unique witness returned done
  rw [equal]
  exact grants

#print axioms Discv5.CandidateInsert.X86_64.universal_trace_granted
end Discv5.CandidateInsert.X86_64
