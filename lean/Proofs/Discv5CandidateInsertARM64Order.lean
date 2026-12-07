import Proofs.Discv5CandidateInsertARM64Find
import Proofs.Discv5NodeCountARM64Round

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)
open Discv5.Model.NodeCount.ARM64 (writeAt write_read write_mem)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

structure OrderFrame (initial before current : State) : Prop where
  memory : current.mem = before.mem
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  countReg : current.readReg64 (.gpr 22) = BitVec.ofNat 64 (count initial)

structure OrderCursor (initial before : State) (site : Site) (index : Nat) (current : State) : Prop where
  cursor : Cursor initial site current
  frame : OrderFrame initial before current
  indexReg : current.readReg64 (.gpr 21) = BitVec.ofNat 64 index

private theorem count_cells {initial s resumed : State} (entry : Entry initial)
    (found : FindReturned initial s resumed) (i : Nat) (inside : i < 8) :
    resumed.mem.cells (countAddress initial + BitVec.ofNat 64 i) =
      initial.mem.cells (countAddress initial + BitVec.ofNat 64 i) := by
  have loan : (lookupLoan initial).Contains (countAddress initial + BitVec.ofNat 64 i) := by
    change (lookupLoan initial).Contains (lookup initial + BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.lookupValid (show 48 + i < 1848 by omega)
  have outside := entry.stackLookup _ loan
  exact (found.outerFrame _ (fun hit => outside (nested_within_stack hit))).trans
    (frame_write_outside entry (by rw [saved_length]; decide) outside)

theorem count_after_find {initial s t : State} (entry : Entry initial) (found : FindReturned initial s t) :
    t.mem.canRead (countAddress initial) 8 = true ∧
      t.mem.read64 (countAddress initial) = BitVec.ofNat 64 (count initial) := by
  have original : initial.mem.canRead (countAddress initial) 8 = true :=
    read_subspan entry.lookupRead (offset := 48) (width := 8) (by change 56 ≤ 1848; decide)
  refine ⟨(Discv5.ENREndpoint.ARM64.canRead_same _ _ (count_cells entry found)).trans original, ?_⟩
  simpa [count] using Discv5.ENREndpoint.ARM64.read64_same _ (count_cells entry found)

theorem reject_duplicate {initial s found : State} (entry : Entry initial)
    (returnInfo : FindReturned initial s found) (duplicate : found.readReg64 .x0 ≠ 0#64) :
    let t := found.setPC (sitePC initial.pc 65)
    Replay initial.pc (returnPC initial) found [event initial.pc 19] t ∧ Cursor initial 65 t := by
  have branch : (!(found.readReg64 .x0 == 0#64)) = true := by simp [duplicate]
  exact returnInfo.cursor.cbnz entry 184 true rfl branch rfl

def startOrderTrace (initial : State) : List Access :=
  [event initial.pc 19, event initial.pc 20 (some (countAddress initial, 8)), event initial.pc 21]

theorem start_order {initial before found : State} (entry : Entry initial)
    (resultInfo : FindReturned initial before found) (newNode : found.readReg64 .x0 = 0#64) :
    ∃ t, Replay initial.pc (returnPC initial) found (startOrderTrace initial) t ∧
      OrderCursor initial found 22 0 t := by
  let t20 := found.setPC (sitePC initial.pc 20)
  let address := t20.readReg64 (.gpr 19) + 48#64
  let t21 := writeAt t20 22 (t20.mem.read64 address) (sitePC initial.pc 21)
  let t22 := writeAt t21 21 0#64 (sitePC initial.pc 22)
  have branch : (!(found.readReg64 .x0 == 0#64)) = false := by simp [newNode]
  have fall := resultInfo.cursor.cbnz (j := 20) entry 184 false rfl branch rfl
  have cursor20 : Cursor initial 20 t20 := fall.2
  have sameAddress : address = countAddress initial := by
    change found.readReg64 (.gpr 19) + 48#64 = _
    rw [resultInfo.lookupReg]
    rfl
  obtain ⟨readable, value⟩ := count_after_find entry resultInfo
  have permission : t20.mem.canRead address 8 = true := sameAddress.symm ▸ readable
  have load := cursor20.load64 (j := 21) entry 22 19 48 (by decide) rfl rfl permission
  have readEvent : event initial.pc 20 (some (address, 8)) = event initial.pc 20 (some (countAddress initial, 8)) :=
    congrArg (fun a => event initial.pc 20 (some (a, 8))) sameAddress
  have readStep : Replay initial.pc (returnPC initial) t20
      [event initial.pc 20 (some (countAddress initial, 8))] t21 := by
    rw [← readEvent]
    exact load.1
  have cursor21 : Cursor initial 21 t21 := load.2
  have zero := cursor21.constant (j := 22) entry 21 0 (by decide) rfl rfl
  refine ⟨t22, fall.1.append (readStep.append zero.1), ⟨zero.2, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · simp only [t22, t21, write_mem]
    rfl
  · exact resultInfo.stack
  · simpa [t22, t21, write_read] using resultInfo.lookupReg
  · simpa [t22, t21, write_read] using resultInfo.nodeReg
  · simpa [t22, t21, write_read, sameAddress] using value
  · simp [t22, write_read]

def orderNext (initial : State) (i : Nat) : Site := if i < count initial then 24 else 33

theorem order_guard {initial before s : State} {i : Nat} (entry : Entry initial)
    (ready : OrderCursor initial before 22 i s) (bounded : i ≤ count initial) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 22, event initial.pc 23] t ∧
      OrderCursor initial before (orderNext initial i) i t := by
  let flags := compareFlags (s.readReg64 (.gpr 21)) (s.readReg64 (.gpr 22))
  let tested := (s.setPState flags).setPC (sitePC initial.pc 23)
  have compareStep := ready.cursor.compare (j := 23) entry 21 22 rfl rfl
  have atBranch : Cursor initial 23 tested := compareStep.2
  have protectedCount := entry.countLimit
  have iNoWrap : (BitVec.ofNat 64 i).toNat = i := by
    change count initial ≤ 16 at protectedCount
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have countNoWrap : (BitVec.ofNat 64 (count initial)).toNat = count initial := by
    change count initial ≤ 16 at protectedCount
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have decides : tested.pstate.c = decide (count initial ≤ i) := by
    change flags.c = _
    rw [compare_carry, ready.indexReg, ready.frame.countReg]
    change decide ((BitVec.ofNat 64 (count initial)).toNat ≤ (BitVec.ofNat 64 i).toNat) = _
    rw [iNoWrap, countNoWrap]
  have preserved (site : Site) : OrderFrame initial before (tested.setPC (sitePC initial.pc site)) :=
    ⟨ready.frame.memory, ready.frame.stack, ready.frame.lookupReg, ready.frame.nodeReg, ready.frame.countReg⟩
  by_cases listed : i < count initial
  · have notTaken : tested.pstate.c = false := by simp [decides, Nat.not_le_of_lt listed]
    have step := atBranch.carry (j := 24) entry 40 false rfl notTaken rfl
    rw [orderNext, if_pos listed]
    exact ⟨_, compareStep.1.append step.1, ⟨step.2, preserved 24, ready.indexReg⟩⟩
  · have taken : tested.pstate.c = true := by simp [decides, Nat.le_of_not_gt listed]
    have step := atBranch.carry (j := 33) entry 40 true rfl taken rfl
    rw [orderNext, if_neg listed]
    exact ⟨_, compareStep.1.append step.1, ⟨step.2, preserved 33, ready.indexReg⟩⟩

structure CloserReady (initial before : State) (index : Nat) (current : State) : Prop where
  scan : OrderCursor initial before 29 index current
  left : current.readReg64 .x0 = node initial
  right : current.readReg64 .x1 = slot initial index
  target : current.readReg64 .x2 = lookup initial

theorem scaled_slot (s : State) (i : Nat) :
    lookup s + BitVec.ofNat 64 i * 112#64 + 56#64 = slot s i := by
  rw [slot_offset, BitVec.add_assoc]
  change lookup s + (BitVec.ofNat 64 i * BitVec.ofNat 64 112 + BitVec.ofNat 64 56) = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm i 112, Nat.add_comm (112*i) 56]

private theorem order_madd {initial s : State} (entry : Entry initial) (ready : Cursor initial 25 s) :
    let value := s.readReg64 (.gpr 19) + s.readReg64 (.gpr 21) * s.readReg64 (.gpr 17)
    let t := writeAt s 1 value (sitePC initial.pc 26)
    Replay initial.pc (returnPC initial) s [event initial.pc 25] t ∧ Cursor initial 26 t := by
  apply ready.write entry 1 _ none
  · change writeAt s 1 _ (s.pc + 4#64) = _
    rw [ready.here, site_add initial.pc 25 26 4#64 rfl]
  · exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.here

def prepareCloserTrace (s : State) : List Access := [event s.pc 24, event s.pc 25,
  event s.pc 26, event s.pc 27, event s.pc 28]

set_option maxHeartbeats 800000 in
theorem prepare_closer {initial before s : State} {i : Nat} (entry : Entry initial)
    (ready : OrderCursor initial before 24 i s) :
    ∃ t, Replay initial.pc (returnPC initial) s (prepareCloserTrace initial) t ∧
      CloserReady initial before i t := by
  let t25 := writeAt s 17 112 (sitePC initial.pc 25)
  let t26 := writeAt t25 1 (t25.readReg64 (.gpr 19) +
    t25.readReg64 (.gpr 21) * t25.readReg64 (.gpr 17)) (sitePC initial.pc 26)
  let t27 := writeAt t26 1 (t26.readReg64 .x1 + 56#64) (sitePC initial.pc 27)
  let t28 := writeAt t27 0 (t27.readReg64 (.gpr 20)) (sitePC initial.pc 28)
  let t29 := writeAt t28 2 (t28.readReg64 (.gpr 19)) (sitePC initial.pc 29)
  have width := ready.cursor.constant (j := 25) entry 17 112 (by decide) rfl rfl
  have at25 : Cursor initial 25 t25 := width.2
  have times := order_madd entry at25
  have at26 : Cursor initial 26 t26 := times.2
  have advance := at26.add (j := 27) entry 1 1 56 (by decide) rfl rfl
  have at27 : Cursor initial 27 t27 := advance.2
  have left := at27.move (j := 28) entry 0 20 (by decide) rfl rfl
  have at28 : Cursor initial 28 t28 := left.2
  have target := at28.move (j := 29) entry 2 19 (by decide) rfl rfl
  have scan : OrderCursor initial before 29 i t29 := by
    refine ⟨target.2, ⟨?_, ready.frame.stack, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [t29, t28, t27, t26, t25, write_mem] using ready.frame.memory
    · simpa [t29, t28, t27, t26, t25, write_read] using ready.frame.lookupReg
    · simpa [t29, t28, t27, t26, t25, write_read] using ready.frame.nodeReg
    · simpa [t29, t28, t27, t26, t25, write_read] using ready.frame.countReg
    · simpa [t29, t28, t27, t26, t25, write_read] using ready.indexReg
  refine ⟨t29, width.1.append (times.1.append (advance.1.append (left.1.append target.1))),
    ⟨scan, ?_, ?_, ?_⟩⟩
  · simpa [t29, t28, t27, t26, t25, write_read] using ready.frame.nodeReg
  · simp [t29, t28, t27, t26, t25, write_read]
    have lookupReg : s.readReg64 (.gpr 19#5) = lookup initial := ready.frame.lookupReg
    have indexReg : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i := ready.indexReg
    rw [lookupReg, indexReg]
    exact scaled_slot initial i
  · simpa [t29, t28, t27, t26, t25, write_read] using ready.frame.lookupReg

end Discv5.CandidateInsert.ARM64
