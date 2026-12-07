import Proofs.Discv5RequestMatchARM64Probe

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def scanTrace (s : State) (index : Nat) : Nat → List Access
  | 0 => [event s.pc 42]
  | count + 1 =>
    probeTrace s index ++
      if qualifies (query s) (slotData s index) then [event s.pc 37, event s.pc 38]
      else [event s.pc 39, event s.pc 40, event s.pc 41] ++ scanTrace s (index + 1) count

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
  let counter := s.readReg64 (.gpr 23)
  (writeAt s 23 (counter - 1#64) (sitePC base 41)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 40 s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 40] (decrementState initial.pc s) ∧
      Cursor initial 41 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[40]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 23) (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 23) (s.readReg64 (.gpr 23) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 40 41 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[40]! = event initial.pc 40 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 23 (s.readReg64 (.gpr 23) - 1#64) (sitePC initial.pc 41) (by decide)
  refine ⟨cursor.instruction entry effect observe_pc, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 152#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 152#64 = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advanceScan {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 39 index (remaining + 1)) :
    ∃ t, Replay initial.pc (returnPC initial) s
      [event initial.pc 39, event initial.pc 40, event initial.pc 41] t ∧
      LoopState initial t (if remaining = 0 then 42 else 18) (index + 1) remaining := by
  obtain ⟨h25, c26⟩ := ready.cursor.addAt (j := 40) entry 22 22 152 (by decide) (by decide) rfl rfl
  obtain ⟨h26, c27⟩ := decrementAt entry c26
  let added := writeAt s 22 (s.readReg64 (.gpr 22) + 152#64) (sitePC initial.pc 40)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 23) = BitVec.ofNat 64 remaining := by
    change (writeAt added 23 (added.readReg64 (.gpr 23) - 1#64) (sitePC initial.pc 41)).readReg64 (.gpr 23) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 23) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 22) = slotAddress (table initial) (index + 1) := by
    change s.readReg64 (.gpr 22) + 152#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  by_cases last : remaining = 0
  · have branch : (!dropped.pstate.z) = false := by rw [zeroFlag, last]; rfl
    obtain ⟨h27, c28⟩ := c27.neAt (j := 42) entry (-92#64) false rfl branch rfl
    exact ⟨_, (h25.append h26).append h27, by
      rw [if_pos last]
      exact ⟨c28, ready.needle, ready.requestId, ready.kind, ready.scratch, moved, stored⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : (!dropped.pstate.z) = true := by
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h27, c16⟩ := c27.neAt (j := 18) entry (-92#64) true rfl branch rfl
    exact ⟨_, (h25.append h26).append h27, by
      rw [if_neg last]
      exact ⟨c16, ready.needle, ready.requestId, ready.kind, ready.scratch, moved, stored⟩⟩

theorem scan {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 18 index (remaining + 1) →
    ∃ t, Replay initial.pc (returnPC initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 43 t ∧
      t.readReg64 .x0 = addressResult initial (search (slotData initial) (query initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (query initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      obtain ⟨last, exit⟩ := next.cursor.constantAt (j := 43) entry 0 0 (by decide) (by decide) rfl rfl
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
    cases q : qualifies (query initial) (slotData initial index)
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      have nextReady : LoopState initial after 18 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, ?_⟩
      · have path := first.append (advance.append last)
        simpa [scanTrace, q, List.append_assoc] using path
      · simpa [search, q] using value
    · simp only [q, if_pos rfl, Bool.false_eq_true, if_false] at result
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, result.1,
        by simpa [search, q, addressResult] using result.2⟩

end Discv5.RequestMatch.ARM64
