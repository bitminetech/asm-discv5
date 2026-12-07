import Proofs.Discv5SessionFindARM64Probe

namespace Discv5.SessionFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def scanTrace (s : State) (index : Nat) : Nat → List Access
  | 0 => [event s.pc 34]
  | count + 1 =>
    probeTrace s index ++
      if qualifies (request s) (endpointBytes s) (slotData s index) then [event s.pc 29, event s.pc 30]
      else [event s.pc 31, event s.pc 32, event s.pc 33] ++ scanTrace s (index + 1) count

def addressResult (s : State) (result : Option Nat) : Address :=
  (result.map (slotAddress (table s))).getD 0

private theorem sub_exact (a b : Address) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

private def decrementState (base : Address) (s : State) : State :=
  let counter := s.readReg64 (.gpr 22)
  (writeAt s 22 (counter - 1#64) (sitePC base 33)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 32 s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 32] (decrementState initial.pc s) ∧
      Cursor initial 33 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[32]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 22) (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 22) (s.readReg64 (.gpr 22) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 32 33 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[32]! = event initial.pc 32 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 22 (s.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 33) (by decide)
  refine ⟨cursor.instruction entry effect observe_pc, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 112#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 112#64 = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advanceScan {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 31 index (remaining + 1)) :
    ∃ t, Replay initial.pc (returnPC initial) s
      [event initial.pc 31, event initial.pc 32, event initial.pc 33] t ∧
      LoopState initial t (if remaining = 0 then 34 else 17) (index + 1) remaining := by
  obtain ⟨h21, c22⟩ := ready.cursor.addAt (j := 32) entry 21 21 112 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := decrementAt entry c22
  let added := writeAt s 21 (s.readReg64 (.gpr 21) + 112#64) (sitePC initial.pc 32)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 22) = BitVec.ofNat 64 remaining := by
    change (writeAt added 22 (added.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 33)).readReg64 (.gpr 22) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 22) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 21) = slotAddress (table initial) (index + 1) := by
    change s.readReg64 (.gpr 21) + 112#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  by_cases last : remaining = 0
  · have branch : (!dropped.pstate.z) = false := by rw [zeroFlag, last]; rfl
    obtain ⟨h23, c24⟩ := c23.neAt (j := 34) entry (-64#64) false rfl branch rfl
    exact ⟨_, (h21.append h22).append h23, by
      rw [if_pos last]
      exact ⟨c24, ready.needle, ready.endpoint, moved, stored⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : (!dropped.pstate.z) = true := by
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h23, c12⟩ := c23.neAt (j := 17) entry (-64#64) true rfl branch rfl
    exact ⟨_, (h21.append h22).append h23, by
      rw [if_neg last]
      exact ⟨c12, ready.needle, ready.endpoint, moved, stored⟩⟩

theorem scan {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 17 index (remaining + 1) →
    ∃ t, Replay initial.pc (returnPC initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 35 t ∧
      t.readReg64 .x0 = addressResult initial (search (slotData initial) (request initial) (endpointBytes initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (endpointBytes initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      obtain ⟨last, exit⟩ := next.cursor.constantAt (j := 35) entry 0 0 (by decide) (by decide) rfl rfl
      refine ⟨_, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        simpa [scanTrace, q, event] using path
      · simp [search, q, addressResult, writeAt]
        rfl
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      have step : Replay initial.pc (returnPC initial) s (scanTrace initial index (0 + 1)) mid := by
        simpa only [scanTrace, q, if_pos rfl] using first
      exact ⟨mid, step, result.1, by simpa [search, q, addressResult] using result.2⟩
  | succ remaining ih =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (endpointBytes initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      have nextReady : LoopState initial after 17 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        simpa [scanTrace, q, List.append_assoc] using path
      · simpa [search, q] using value
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, result.1,
        by simpa [search, q, addressResult] using result.2⟩

end Discv5.SessionFind.ARM64
