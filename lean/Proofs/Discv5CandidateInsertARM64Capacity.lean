import Proofs.Discv5CandidateInsertARM64Scan

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
open Discv5.Model.NodeCount.ARM64 (writeAt write_read)

structure ShiftStart (initial before : State) (index next : Nat) (current : State) : Prop where
  cursor : Cursor initial 38 current
  memory : current.mem = before.mem
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  indexReg : current.readReg64 (.gpr 21) = BitVec.ofNat 64 index
  shiftReg : current.readReg64 (.gpr 22) = BitVec.ofNat 64 next

private theorem width_bound {initial : State} (entry : Entry initial) {i : Nat} (valid : i ≤ count initial) :
    (BitVec.ofNat 64 i).toNat = i := by
  have c := entry.countLimit
  change count initial ≤ 16 at c
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def capacityNext (index : Nat) : Site := if index < capacity then 35 else 65

theorem capacity_guard {initial before s : State} {i : Nat} (entry : Entry initial)
    (ready : OrderCursor initial before 33 i s) (valid : i ≤ count initial) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 33, event initial.pc 34] t ∧
      OrderCursor initial before (capacityNext i) i t := by
  let flags := compareFlags (s.readReg64 (.gpr 21)) 16#64
  let tested := (s.setPState flags).setPC (sitePC initial.pc 34)
  have compareStep := ready.cursor.compareImmediate (j := 34) entry 21 16 rfl rfl
  have at34 : Cursor initial 34 tested := compareStep.2
  have decides : tested.pstate.c = decide (capacity ≤ i) := by
    change flags.c = _
    rw [compare_carry, ready.indexReg]
    change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = decide (16 ≤ i)
    rw [width_bound entry valid]
  have preserved (site : Site) : OrderFrame initial before (tested.setPC (sitePC initial.pc site)) :=
    ⟨ready.frame.memory, ready.frame.stack, ready.frame.lookupReg, ready.frame.nodeReg, ready.frame.countReg⟩
  by_cases inside : i < capacity
  · have bit : tested.pstate.c = false := by simp [decides, Nat.not_le_of_lt inside]
    have take := at34.carry (j := 35) entry 124 false rfl bit rfl
    rw [capacityNext, if_pos inside]
    exact ⟨_, compareStep.1.append take.1, ⟨take.2, preserved 35, ready.indexReg⟩⟩
  · have bit : tested.pstate.c = true := by simp [decides, Nat.le_of_not_gt inside]
    have take := at34.carry (j := 65) entry 124 true rfl bit rfl
    rw [capacityNext, if_neg inside]
    exact ⟨_, compareStep.1.append take.1, ⟨take.2, preserved 65, ready.indexReg⟩⟩

def startShiftTrace (initial : State) : List Access :=
  [event initial.pc 35, event initial.pc 36] ++ if count initial < 16 then [] else [event initial.pc 37]

theorem start_shift {initial before s : State} {i : Nat} (entry : Entry initial)
    (ready : OrderCursor initial before 35 i s) :
    ∃ t, Replay initial.pc (returnPC initial) s (startShiftTrace initial) t ∧
      ShiftStart initial before i (min (count initial) 15) t := by
  let flags := compareFlags (s.readReg64 (.gpr 22)) 16#64
  let tested := (s.setPState flags).setPC (sitePC initial.pc 36)
  have compareStep := ready.cursor.compareImmediate (j := 36) entry 22 16 rfl rfl
  have at36 : Cursor initial 36 tested := compareStep.2
  have decides : tested.pstate.c = decide (16 ≤ count initial) := by
    change flags.c = _
    rw [compare_carry, ready.frame.countReg]
    change decide (16 ≤ (BitVec.ofNat 64 (count initial)).toNat) = _
    rw [width_bound entry (Nat.le_refl _)]
  by_cases undersized : count initial < 16
  · have bit : ConditionHolds .CC tested.pstate = true := by
      simp [ConditionHolds, decides, Nat.not_le_of_lt undersized]
    have branch := at36.conditional (j := 38) entry .CC 8 true rfl bit rfl
    rw [startShiftTrace, if_pos undersized, List.append_nil]
    refine ⟨_, compareStep.1.append branch.1, ⟨branch.2, ready.frame.memory, ready.frame.stack,
      ready.frame.lookupReg, ready.frame.nodeReg, ready.indexReg, ?_⟩⟩
    rw [Nat.min_eq_left (by omega)]
    exact ready.frame.countReg
  · let t37 := tested.setPC (sitePC initial.pc 37)
    let t38 := writeAt t37 22 15#64 (sitePC initial.pc 38)
    have bit : ConditionHolds .CC tested.pstate = false := by
      simp [ConditionHolds, decides, Nat.le_of_not_gt undersized]
    have branch := at36.conditional (j := 37) entry .CC 8 false rfl bit rfl
    have at37 : Cursor initial 37 t37 := branch.2
    have cap := at37.constant (j := 38) entry 22 15 (by decide) rfl rfl
    rw [startShiftTrace, if_neg undersized]
    refine ⟨t38, compareStep.1.append (branch.1.append cap.1),
      ⟨cap.2, ready.frame.memory, ready.frame.stack, ?_, ?_, ?_, ?_⟩⟩
    · simpa [t38, write_read] using ready.frame.lookupReg
    · simpa [t38, write_read] using ready.frame.nodeReg
    · simpa [t38, write_read] using ready.indexReg
    · simp [t38, write_read, Nat.min_eq_right (by omega : 15 ≤ count initial)]

end Discv5.CandidateInsert.ARM64
