import Proofs.Discv5CandidateInsertX86_64Committed

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
open Discv5.Copy.X86_64 (readBytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem start_slot {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (frame : StackFrame initial s.mem) {i : Nat} (bound : i < capacity) :
    readBytes s.mem (slot initial i) 112 = readBytes initial.mem (slot initial i) 112 := by
  apply readBytes_congr
  intro j hj
  apply frame.outside
  intro hit
  have point := offset_in (slotExtentValid entry bound (by decide : 112 ≤ 112)) hj
  exact table_stack_separate entry _ (slotExtentTable entry bound (by decide : 112 ≤ 112) point) hit

theorem start_node {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (frame : StackFrame initial s.mem) : readBytes s.mem (node initial) 104 = readBytes initial.mem (node initial) 104 := by
  apply readBytes_congr
  intro j hj
  apply frame.outside
  intro hit
  exact (entry.writableSeparate (nodeLoan initial) (by simp)).1 _ (offset_in entry.nodeValid hj) hit

theorem start_count {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (frame : StackFrame initial s.mem) : s.mem.readSize .q (countAddress initial) = initial.mem.readSize .q (countAddress initial) := by
  apply read_word_unchanged
  intro j hj
  apply frame.outside
  intro hit
  exact table_stack_separate entry _ (count_word_table entry j hj) hit

theorem protected_node {a : Authority} {initial s t : Cpu} (entry : Entry a initial)
    (same : ∀ p, ¬(stack initial).Contains p → (∀ i, i < capacity → ¬(⟨slot initial i, 112⟩ : Region).Contains p) → t.mem.read p = s.mem.read p) :
    readBytes t.mem (node initial) 104 = readBytes s.mem (node initial) 104 := by
  apply readBytes_congr
  intro j hj
  have point := offset_in entry.nodeValid hj
  apply same
  · intro hit
    exact (entry.writableSeparate (nodeLoan initial) (by simp)).1 _ point hit
  · intro i hi hit
    exact (entry.writableSeparate (nodeLoan initial) (by simp)).2 _ point (slotExtentTable entry hi (by decide : 112 ≤ 112) hit)

theorem protected_count {a : Authority} {initial s t : Cpu} (entry : Entry a initial)
    (same : ∀ p, ¬(stack initial).Contains p → (∀ i, i < capacity → ¬(⟨slot initial i, 112⟩ : Region).Contains p) → t.mem.read p = s.mem.read p) :
    t.mem.readSize .q (countAddress initial) = s.mem.readSize .q (countAddress initial) := by
  apply read_word_unchanged
  intro j hj
  have point := offset_in (countValid entry) hj
  apply same
  · intro hit
    exact table_stack_separate entry _ (count_word_table entry j hj) hit
  · intro i hi hit
    exact countSlotDisjoint entry hi _ point hit

theorem placed_count {a : Authority} {initial s t : Cpu} {index : Nat} (entry : Entry a initial)
    (bound : index < capacity)
    (same : ∀ p, ¬(stack initial).Contains p → ¬(⟨slot initial index, 104⟩ : Region).Contains p → t.mem.read p = s.mem.read p) :
    t.mem.readSize .q (countAddress initial) = s.mem.readSize .q (countAddress initial) := by
  apply read_word_unchanged
  intro j hj
  have point := offset_in (countValid entry) hj
  apply same
  · intro hit
    exact table_stack_separate entry _ (count_word_table entry j hj) hit
  · intro hit
    have full : (⟨slot initial index, 112⟩ : Region).Contains (countAddress initial + BitVec.ofNat 64 j) := by
      change (slot initial index).toNat ≤ _ ∧ _ < (slot initial index).toNat + 112
      change (slot initial index).toNat ≤ _ ∧ _ < (slot initial index).toNat + 104 at hit
      omega
    exact countSlotDisjoint entry bound _ point full

theorem placed_other {a : Authority} {initial s t : Cpu} {index j : Nat} (entry : Entry a initial)
    (bound : index < capacity) (within : j < capacity) (different : j ≠ index)
    (same : ∀ p, ¬(stack initial).Contains p → ¬(⟨slot initial index, 104⟩ : Region).Contains p → t.mem.read p = s.mem.read p) :
    readBytes t.mem (slot initial j) 112 = readBytes s.mem (slot initial j) 112 := by
  apply readBytes_congr
  intro k hk
  have point := offset_in (slotExtentValid entry within (by decide : 112 ≤ 112)) hk
  apply same
  · intro hit
    exact table_stack_separate entry _ (slotExtentTable entry within (by decide : 112 ≤ 112) point) hit
  · intro hit
    have full : (⟨slot initial index, 112⟩ : Region).Contains (slot initial j + BitVec.ofNat 64 k) := by
      change (slot initial index).toNat ≤ _ ∧ _ < (slot initial index).toNat + 112
      change (slot initial index).toNat ≤ _ ∧ _ < (slot initial index).toNat + 104 at hit
      omega
    exact slotsDisjoint entry within bound different _ point full


theorem insertOutcome {a : Authority} {initial s : Cpu} {index : Nat}
    (entry : Entry a initial) (ready : ShiftReady initial s index)
    (inside : index < capacity) (ordered : index ≤ lastSlot initial) :
    ∃ (final : Cpu) (trace : List Access), NativeTrace initial.rip (continuation initial) s trace final ∧
      ABIFrame initial final ∧ MutableFrame initial final.mem ∧ ambient final = ambient initial ∧ final.regs.rax = 1#64 ∧
      (final.mem.readSize .q (countAddress initial)).toNat = min (count initial + 1) capacity ∧
      (∀ j, j < capacity → loadCandidate final.mem (slot initial j) =
        if j = index then ⟨readNode initial.mem (node initial), 0⟩
        else readSlot initial initial (if index < j ∧ j ≤ lastSlot initial then j - 1 else j)) ∧
      trace.length = 125 * (lastSlot initial - index) + 133 := by
  have bound : lastSlot initial < capacity := by
    unfold lastSlot
    have h := Nat.min_le_right (count initial) (capacity - 1)
    unfold capacity Discv5.Reference.CandidateFind.capacity at *
    omega
  obtain ⟨shifted, placed, final, trace, native, abi, frame, stable, result, slots, stableBytes, copied, outside, finalMem, length⟩ :=
    insertRun entry ready.mutable inside bound ordered
  have countSame : placed.mem.readSize .q (countAddress initial) = initial.mem.readSize .q (countAddress initial) :=
    (placed_count entry inside outside).trans ((protected_count entry stableBytes).trans (start_count entry ready.cursor.frame))
  have nodeSame : readBytes shifted.mem (node initial) 104 = readBytes initial.mem (node initial) 104 :=
    (protected_node entry stableBytes).trans (start_node entry ready.cursor.frame)
  refine ⟨final, trace, native, abi, frame, stable, result, ?_, ?_, length⟩
  · rw [finalMem, committed_count entry inside, countSame, clampedWord_value _ entry.countLimit]
    change (BitVec.ofNat 64 (min (count initial + 1) 16)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show min (count initial + 1) 16 < 2^64 from Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide))]
    rfl
  · intro j hj
    rw [finalMem]
    by_cases equal : j = index
    · subst j
      rw [if_pos rfl]
      have front := (committed_front entry inside placed.mem).trans (copied.trans nodeSame)
      have peer := node_agreement front
      have status := committed_status entry inside placed.mem
      unfold loadCandidate
      rw [peer, status]
    · rw [if_neg equal]
      have bytes := (committed_other entry inside hj equal placed.mem).trans (placed_other entry inside hj equal outside)
      rw [slots j hj] at bytes
      let source := if index < j ∧ j ≤ lastSlot initial then j - 1 else j
      have sourceBound : source < capacity := by dsimp [source]; split <;> omega
      have all := bytes.trans (start_slot entry ready.cursor.frame sourceBound)
      have candidate := candidate_agreement all
      exact candidate

end Discv5.CandidateInsert.X86_64
