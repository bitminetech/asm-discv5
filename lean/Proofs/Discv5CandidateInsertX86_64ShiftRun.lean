import Proofs.Discv5CandidateInsertX86_64ShiftStep

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

structure ShiftDone (initial s : Cpu) (index : Nat) : Prop where
  cursor : MutableCursor initial 49 s
  stackPtr : s.regs.rsp = Discv5.Bucket.X86_64.spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  indexReg : s.regs.r12 = BitVec.ofNat 64 index

theorem shiftRun {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (index : Nat) (inside : index < capacity) (next : Nat) (bound : next < capacity)
    (ordered : index ≤ next) {s : Cpu} (ready : MutableShiftReady initial s index next) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧ ShiftDone initial t index ∧
      (∀ i, i < capacity → Discv5.Copy.X86_64.readBytes t.mem (slot initial i) 112 =
        Discv5.Copy.X86_64.readBytes s.mem (slot initial (if index < i ∧ i ≤ next then i - 1 else i)) 112) ∧
      (∀ p, ¬(stack initial).Contains p → (∀ i, i < capacity → ¬(⟨slot initial i, 112⟩ : Region).Contains p) → t.mem.read p = s.mem.read p) ∧
      trace.length = 125 * (next - index) + 2 := by
  induction next generalizing s with
  | zero =>
    have equal : index = 0 := by omega
    obtain ⟨t, run, cursor, regs, mem⟩ := mutableShiftCheck entry ready inside bound
    have cursor' : MutableCursor initial 49 t := by simpa [equal] using cursor
    refine ⟨t, _, NativeTrace.ofReplay run, ⟨cursor', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [regs]; exact ready.stackPtr
    · rw [regs]; exact ready.scratchReg
    · rw [regs]; exact ready.lookupReg
    · rw [regs]; exact ready.nodeReg
    · rw [regs]; exact ready.indexReg
    · intro i hi
      rw [mem, if_neg (show ¬ (index < i ∧ i ≤ 0) by omega)]
    · intro p _ _; rw [mem]
    · simp [shiftCheckTrace, equal]
  | succ n ih =>
    by_cases equal : index = n + 1
    · obtain ⟨t, run, cursor, regs, mem⟩ := mutableShiftCheck entry ready inside bound
      have cursor' : MutableCursor initial 49 t := by simpa [equal] using cursor
      refine ⟨t, _, NativeTrace.ofReplay run, ⟨cursor', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [regs]; exact ready.stackPtr
      · rw [regs]; exact ready.scratchReg
      · rw [regs]; exact ready.lookupReg
      · rw [regs]; exact ready.nodeReg
      · rw [regs]; exact ready.indexReg
      · intro i hi
        rw [mem, if_neg (show ¬ (index < i ∧ i ≤ n + 1) by omega)]
      · intro p _ _; rw [mem]
      · simp [shiftCheckTrace, equal]
    · have more : index < n + 1 := by omega
      obtain ⟨u, firstTrace, first, nextReady, copied, unchanged, pointwise, firstLength⟩ :=
        shiftStep entry ready inside bound more
      have nextReady' : MutableShiftReady initial u index n := by simpa using nextReady
      obtain ⟨t, restTrace, rest, done, table, restPointwise, restLength⟩ :=
        ih (by omega) (by omega) nextReady'
      refine ⟨t, firstTrace ++ restTrace, first.append rest, done, ?_, ?_, ?_⟩
      · intro i hi
        rw [table i hi]
        by_cases shifted : index < i ∧ i ≤ n
        · rw [if_pos shifted, if_pos (show index < i ∧ i ≤ n + 1 by omega)]
          exact unchanged (i - 1) (by omega) (by omega)
        · rw [if_neg shifted]
          by_cases last : i = n + 1
          · subst i
            rw [copied]
            simp [show index < n + 1 ∧ n + 1 ≤ n + 1 by omega]
          · rw [unchanged i hi last]
            simp [show ¬ (index < i ∧ i ≤ n + 1) by omega]
      · intro p offStack offSlots
        rw [restPointwise p offStack offSlots, pointwise p offStack (offSlots _ bound)]
      · simp only [List.length_append, firstLength, restLength]
        omega

end Discv5.CandidateInsert.X86_64
