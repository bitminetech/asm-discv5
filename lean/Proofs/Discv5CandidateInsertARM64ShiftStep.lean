import Proofs.Discv5CandidateInsertARM64ShiftMemory

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)
open Discv5.Model.NodeCount.ARM64 (writeAt write_mem write_read)

def shiftNext (index next : Nat) : Site := if next ≤ index then 48 else 40

theorem shift_guard {initial before s : State} {index next : Nat} (entry : Entry initial)
    (ready : ShiftStart initial before index next s) (indexBound : index < capacity)
    (nextBound : next < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 38, event initial.pc 39] t ∧
      Cursor initial (shiftNext index next) t ∧ t.mem = before.mem ∧
      t.sp = (frame initial).base ∧ t.readReg64 (.gpr 19) = lookup initial ∧
      t.readReg64 (.gpr 20) = node initial ∧ t.readReg64 (.gpr 21) = BitVec.ofNat 64 index ∧
      t.readReg64 (.gpr 22) = BitVec.ofNat 64 next := by
  let flags := compareFlags (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 21))
  let tested := (s.setPState flags).setPC (sitePC initial.pc 39)
  have compareStep := ready.cursor.compare (j := 39) entry 22 21 rfl rfl
  have at39 : Cursor initial 39 tested := compareStep.2
  have width {i : Nat} (bound : i < capacity) : (BitVec.ofNat 64 i).toNat = i := by
    change i < 16 at bound
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have condition : ConditionHolds .LS tested.pstate = decide (next ≤ index) := by
    change (!(flags.c && !flags.z)) = _
    rw [compare_carry, compare_zero, ready.shiftReg, ready.indexReg, width indexBound, width nextBound]
    have equal : (BitVec.ofNat 64 next = BitVec.ofNat 64 index) ↔ next = index := by
      simpa only [width indexBound, width nextBound] using
        (BitVec.toNat_inj.symm : (BitVec.ofNat 64 next = BitVec.ofNat 64 index) ↔
          (BitVec.ofNat 64 next).toNat = (BitVec.ofNat 64 index).toNat)
    simp only [equal]
    by_cases same : next = index
    · subst index
      simp
    · by_cases ordered : next ≤ index
      · have opposite : ¬index ≤ next := by omega
        simp [opposite, ordered]
      · have opposite : index ≤ next := by omega
        simp [same, opposite, ordered]
  by_cases finished : next ≤ index
  · have test : ConditionHolds .LS tested.pstate = true := by simp [condition, finished]
    have branch := at39.conditional (j := 48) entry .LS 36 true rfl test rfl
    rw [shiftNext, if_pos finished]
    exact ⟨_, compareStep.1.append branch.1, branch.2, ready.memory, ready.stack,
      ready.lookupReg, ready.nodeReg, ready.indexReg, ready.shiftReg⟩
  · have test : ConditionHolds .LS tested.pstate = false := by simp [condition, finished]
    have branch := at39.conditional (j := 40) entry .LS 36 false rfl test rfl
    rw [shiftNext, if_neg finished]
    exact ⟨_, compareStep.1.append branch.1, branch.2, ready.memory, ready.stack,
      ready.lookupReg, ready.nodeReg, ready.indexReg, ready.shiftReg⟩

private theorem sub_one (value : Address) : (AddWithCarry64 value (~~~1#64) true).1 = value - 1#64 := by
  change (1#65 + ((~~~1#64).setWidth 65 + value.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~1#64 + value) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~1#64), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem decrement_shift {initial s : State} (entry : Entry initial) (ready : Cursor initial 40 s) :
    let t := writeAt s 22 (s.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 41)
    Replay initial.pc (returnPC initial) s [event initial.pc 40] t ∧ Cursor initial 41 t := by
  apply ready.write entry 22 _ none
  · change writeAt s 22 (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).1 (s.pc + 4#64) = _
    rw [sub_one, ready.here, site_add initial.pc 40 41 4#64 rfl]
  · exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.here

private theorem shift_madd {initial s : State} (entry : Entry initial) (ready : Cursor initial 42 s) :
    let value := s.readReg64 (.gpr 19) + s.readReg64 (.gpr 22) * s.readReg64 (.gpr 17)
    let t := writeAt s 1 value (sitePC initial.pc 43)
    Replay initial.pc (returnPC initial) s [event initial.pc 42] t ∧ Cursor initial 43 t := by
  apply ready.write entry 1 _ none
  · change writeAt s 1 _ (s.pc + 4#64) = _
    rw [ready.here, site_add initial.pc 42 43 4#64 rfl]
  · exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.here

theorem slot_succ (s : State) (i : Nat) : slot s i + 112#64 = slot s (i + 1) := by
  rw [slot_offset, slot_offset, BitVec.add_assoc]
  change lookup s + (BitVec.ofNat 64 (56 + 112*i) + BitVec.ofNat 64 112) = _
  rw [← BitVec.ofNat_add]
  congr 2

def shiftArguments (base : Address) : List Access :=
  [event base 40, event base 41, event base 42, event base 43, event base 44, event base 45]

structure ShiftReady (initial before : State) (index next : Nat) (current : State) : Prop where
  cursor : Cursor initial 46 current
  memory : current.mem = before.mem
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  indexReg : current.readReg64 (.gpr 21) = BitVec.ofNat 64 index
  shiftReg : current.readReg64 (.gpr 22) = BitVec.ofNat 64 (next - 1)
  destination : current.readReg64 .x0 = slot initial next
  source : current.readReg64 .x1 = slot initial (next - 1)
  width : current.readReg64 .x2 = 112#64

set_option maxHeartbeats 600000 in
theorem prepare_shift {initial before s : State} {index next : Nat} (entry : Entry initial)
    (cursor : Cursor initial 40 s) (memory : s.mem = before.mem) (stack : s.sp = (frame initial).base)
    (lookupReg : s.readReg64 (.gpr 19) = lookup initial) (nodeReg : s.readReg64 (.gpr 20) = node initial)
    (indexReg : s.readReg64 (.gpr 21) = BitVec.ofNat 64 index)
    (shiftReg : s.readReg64 (.gpr 22) = BitVec.ofNat 64 next)
    (positive : 0 < next) (bound : next < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s (shiftArguments initial.pc) t ∧
      ShiftReady initial before index next t := by
  let t41 := writeAt s 22 (s.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 41)
  let t42 := writeAt t41 17 112 (sitePC initial.pc 42)
  let t43 := writeAt t42 1 (t42.readReg64 (.gpr 19) +
    t42.readReg64 (.gpr 22) * t42.readReg64 (.gpr 17)) (sitePC initial.pc 43)
  let t44 := writeAt t43 1 (t43.readReg64 .x1 + 56#64) (sitePC initial.pc 44)
  let t45 := writeAt t44 0 (t44.readReg64 .x1 + 112#64) (sitePC initial.pc 45)
  let t46 := writeAt t45 2 112 (sitePC initial.pc 46)
  have dec := decrement_shift entry cursor
  have at41 : Cursor initial 41 t41 := dec.2
  have size := at41.constant (j := 42) entry 17 112 (by decide) rfl rfl
  have at42 : Cursor initial 42 t42 := size.2
  have times := shift_madd entry at42
  have at43 : Cursor initial 43 t43 := times.2
  have first := at43.add (j := 44) entry 1 1 56 (by decide) rfl rfl
  have at44 : Cursor initial 44 t44 := first.2
  have second := at44.add (j := 45) entry 0 1 112 (by decide) rfl rfl
  have at45 : Cursor initial 45 t45 := second.2
  have width := at45.constant (j := 46) entry 2 112 (by decide) rfl rfl
  have decremented : s.readReg64 (.gpr 22#5) - 1#64 = BitVec.ofNat 64 (next - 1) := by
    rw [show s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 next from shiftReg]
    apply BitVec.eq_of_toNat_eq
    change next < 16 at bound
    have h : (BitVec.ofNat 64 next).toNat = next := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have exactSub : (1#64).toNat ≤ (BitVec.ofNat 64 next).toNat := by rw [h]; exact positive
    rw [BitVec.toNat_sub_of_le exactSub, h]
    change next - 1 = (BitVec.ofNat 64 (next - 1)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have source : t44.readReg64 .x1 = slot initial (next - 1) := by
    simp [t44, t43, t42, t41, write_read]
    rw [show s.readReg64 (.gpr 19#5) = lookup initial from lookupReg, decremented]
    exact scaled_slot initial (next - 1)
  refine ⟨t46, dec.1.append (size.1.append (times.1.append (first.1.append (second.1.append width.1)))),
    ⟨width.2, ?_, stack, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [t46, t45, t44, t43, t42, t41, write_mem] using memory
  · simpa [t46, t45, t44, t43, t42, t41, write_read] using lookupReg
  · simpa [t46, t45, t44, t43, t42, t41, write_read] using nodeReg
  · simpa [t46, t45, t44, t43, t42, t41, write_read] using indexReg
  · simpa [t46, t45, t44, t43, t42, t41, write_read] using decremented
  · change t44.readReg64 .x1 + 112#64 = _
    rw [source, slot_succ, Nat.sub_add_cancel positive]
  · simpa [t46, t45, write_read] using source
  · simp [t46, write_read]

end Discv5.CandidateInsert.ARM64
