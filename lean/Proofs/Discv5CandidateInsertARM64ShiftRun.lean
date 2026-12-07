import Proofs.Discv5CandidateInsertARM64ShiftStep
import Proofs.Discv5CandidateInsertARM64Copy

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

def shiftCheck (base : Address) : List Access := [event base 38, event base 39]

def moveSlotTrace (initial : State) (next : Nat) : List Access :=
  shiftArguments initial.pc ++ copyTrace initial.pc 46 (slot initial next) (slot initial (next-1)) 112 ++
    [event initial.pc 47]

theorem slot_read {initial : State} (entry : Entry initial) {i : Nat} (valid : i < capacity) :
    initial.mem.canRead (slot initial i) 112 = true := by
  rw [slot_offset]
  apply read_subspan entry.lookupRead
  change i < 16 at valid
  change 56 + 112*i + 112 ≤ 1848
  omega

theorem slot_write {initial : State} (entry : Entry initial) {i width : Nat}
    (valid : i < capacity) (fits : width ≤ 112) : initial.mem.canWrite (slot initial i) width = true := by
  rw [slot_table_offset]
  apply perm_subspan entry.tableWrite
  change i < 16 at valid
  change 8 + 112*i + width ≤ 1800
  omega

theorem slot_contains {initial : State} (entry : Entry initial) {i width : Nat}
    (valid : i < capacity) (fits : width ≤ 112) {p : Address}
    (inside : Discv5.Zero.ARM64.Within (slot initial i) width p) : (tableLoan initial).Contains p := by
  obtain ⟨j, bound, rfl⟩ := inside
  exact slot_in_table entry valid (by omega)

theorem move_slot {initial before s : State} {index next : Nat} (copy : CheckedCopy) (entry : Entry initial)
    (cursor : Cursor initial 40 s) (memory : s.mem = before.mem) (data : DataFrame initial s.mem)
    (stack : s.sp = (frame initial).base) (lookupReg : s.readReg64 (.gpr 19) = lookup initial)
    (nodeReg : s.readReg64 (.gpr 20) = node initial) (indexReg : s.readReg64 (.gpr 21) = BitVec.ofNat 64 index)
    (shiftReg : s.readReg64 (.gpr 22) = BitVec.ofNat 64 next) (positive : 0 < next) (bound : next < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s (moveSlotTrace initial next) t ∧
      ShiftStart initial t index (next-1) t ∧ t.mem = shiftSlot initial s.mem next := by
  obtain ⟨args, prepare, ready⟩ := prepare_shift entry cursor memory stack lookupReg nodeReg indexReg shiftReg
    positive bound
  have previous : next - 1 < capacity := by omega
  have copyArgs : CopyArgs initial args 46 (slot initial next) (slot initial (next-1)) 112 := by
    refine ⟨ready.cursor, ?_, ready.stack, ready.destination, ready.source, ?_, slot_valid entry previous,
      slot_valid entry bound, slot_read entry previous, slot_write entry bound (by decide),
      fun _ hit => slot_contains entry bound (by decide) hit, ?_⟩
    · rwa [ready.memory, ← memory]
    · rw [ready.width]
      rfl
    · intro p fromSource toDestination
      obtain ⟨i, hi, source⟩ := fromSource
      obtain ⟨j, hj, destination⟩ := toDestination
      have sourceContains : (Region.mk (slot initial (next-1)) 112).Contains p :=
        source.symm ▸ offset_in (slot_valid entry previous) hi
      have destinationContains : (Region.mk (slot initial next) 112).Contains p :=
        destination.symm ▸ offset_in (slot_valid entry bound) hj
      exact slots_separate entry previous bound (by omega) p sourceContains destinationContains
  obtain ⟨shifted, called, result⟩ := call_copy copy entry copyArgs (next := 47) (-11960) rfl rfl
    (linked_targets initial.pc).2.2.2.1
  let t := shifted.setPC (sitePC initial.pc 38)
  have jump := result.cursor.jump (j := 38) entry (-36) rfl rfl
  refine ⟨t, (prepare.append called).append jump.1,
    ⟨jump.2, rfl, result.stack.trans ready.stack,
      (result.kept 19 (by decide) (by decide)).trans ready.lookupReg,
      (result.kept 20 (by decide) (by decide)).trans ready.nodeReg,
      (result.kept 21 (by decide) (by decide)).trans ready.indexReg,
      (result.kept 22 (by decide) (by decide)).trans ready.shiftReg⟩, ?_⟩
  change shifted.mem = _
  rw [result.memory, ready.memory, ← memory]
  rfl

def shiftTrace (initial : State) (last : Nat) : Nat → List Access
  | 0 => shiftCheck initial.pc
  | steps+1 => shiftCheck initial.pc ++ moveSlotTrace initial last ++ shiftTrace initial (last-1) steps

structure Placement (initial current : State) (index : Nat) : Prop where
  cursor : Cursor initial 48 current
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  indexReg : current.readReg64 (.gpr 21) = BitVec.ofNat 64 index

theorem shift_loop {initial before s : State} (copy : CheckedCopy) (entry : Entry initial)
    (index steps : Nat) (indexBound : index < capacity) (lastBound : index + steps < capacity)
    (start : ShiftStart initial before index (index+steps) s) (data : DataFrame initial s.mem) :
    ∃ t, Replay initial.pc (returnPC initial) s (shiftTrace initial (index+steps) steps) t ∧
      Placement initial t index ∧ t.mem = shiftTail initial (index+steps) steps s.mem := by
  induction steps generalizing before s with
  | zero =>
    obtain ⟨t, checked, cursor, memory, stack, lookupReg, nodeReg, indexReg, _⟩ :=
      shift_guard entry start indexBound lastBound
    have exit : shiftNext index (index + 0) = 48 := by simp [shiftNext]
    rw [exit] at cursor
    exact ⟨t, checked, ⟨cursor, stack, lookupReg, nodeReg, indexReg⟩, memory.trans start.memory.symm⟩
  | succ steps ih =>
    let last := index + (steps+1)
    obtain ⟨u, checked, cursor, memory, stack, lookupReg, nodeReg, indexReg, shiftReg⟩ :=
      shift_guard entry start indexBound lastBound
    have uMem : u.mem = s.mem := memory.trans start.memory.symm
    have resume : shiftNext index last = 40 := by
      have more : ¬last ≤ index := by dsimp [last]; omega
      simp [shiftNext, more]
    rw [resume] at cursor
    obtain ⟨v, moved, ready, changed⟩ := move_slot copy entry cursor memory (uMem.symm ▸ data)
      stack lookupReg nodeReg indexReg shiftReg (next := last) (by dsimp [last]; omega) lastBound
    rw [uMem] at changed
    have prev : last - 1 = index + steps := by dsimp [last]
    have retained : DataFrame initial v.mem := changed.symm ▸ shift_frame entry data last lastBound
    rw [prev] at ready
    obtain ⟨t, tail, place, finalMem⟩ := ih (by omega) ready retained
    refine ⟨t, ?_, place, ?_⟩
    · change Replay initial.pc (returnPC initial) s
        (shiftCheck initial.pc ++ moveSlotTrace initial last ++ shiftTrace initial (last-1) steps) t
      rw [prev]
      exact (checked.append moved).append tail
    · change t.mem = shiftTail initial (last-1) steps (shiftSlot initial s.mem last)
      rw [prev, ← changed]
      exact finalMem

end Discv5.CandidateInsert.ARM64
