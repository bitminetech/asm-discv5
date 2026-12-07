import Proofs.Discv5ChallengeFindARM64Control
import Proofs.Discv5ChallengeFindARM64Restore

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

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
  (writeAt s 23 (counter - 1#64) (sitePC base 54)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 53 s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 53] (decrementState initial.pc s) ∧
      Cursor initial 54 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[53]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 23) (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 23) (s.readReg64 (.gpr 23) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 53 54 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[53]! = event initial.pc 53 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 23 (s.readReg64 (.gpr 23) - 1#64) (sitePC initial.pc 54) (by decide)
  refine ⟨cursor.instruction entry effect observe_pc, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 136#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 136#64 = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem advanceScan {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 52 index (remaining + 1)) :
    ∃ t, Replay initial.pc (returnPC initial) s
      [event initial.pc 52, event initial.pc 53, event initial.pc 54] t ∧
      LoopState initial t (if remaining = 0 then 55 else 21) (index + 1) remaining ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  obtain ⟨h21, c22⟩ := ready.cursor.addAt (j := 53) entry 22 22 136 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := decrementAt entry c22
  let added := writeAt s 22 (s.readReg64 (.gpr 22) + 136#64) (sitePC initial.pc 53)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 23) = BitVec.ofNat 64 remaining := by
    change (writeAt added 23 (added.readReg64 (.gpr 23) - 1#64) (sitePC initial.pc 54)).readReg64 (.gpr 23) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 23) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 22) = slotAddress (table initial) (index + 1) := by
    change s.readReg64 (.gpr 22) + 136#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 23)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  have kept : dropped.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) :=
    (write_other added 23 24 (added.readReg64 (.gpr 23) - 1#64) (sitePC initial.pc 54) (by decide)).trans (write_other s 22 24 _ _ (by decide))
  by_cases last : remaining = 0
  · have branch : (!dropped.pstate.z) = false := by rw [zeroFlag, last]; rfl
    obtain ⟨h23, c24⟩ := c23.neAt (j := 55) entry (-132#64) false rfl branch rfl
    refine ⟨_, (h21.append h22).append h23, ?_, rfl, kept⟩
    rw [if_pos last]
    exact ⟨c24, ready.needle, ready.endpoint, ready.fallback, moved, stored, ready.clock⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : (!dropped.pstate.z) = true := by
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h23, c12⟩ := c23.neAt (j := 21) entry (-132#64) true rfl branch rfl
    refine ⟨_, (h21.append h22).append h23, ?_, rfl, kept⟩
    rw [if_neg last]
    exact ⟨c12, ready.needle, ready.endpoint, ready.fallback, moved, stored, ready.clock⟩

def spareAddress (s : State) (spare : Option (Nat × Address)) : Address :=
  addressResult s (spare.map Prod.fst)

def choiceTrace (s : State) : List Access :=
  [event s.pc 55, event s.pc 56] ++ if any s = 0#64 then [] else [event s.pc 57]

theorem pick_spare {initial s : State} (entry : Entry initial) {index : Nat}
    (ready : LoopState initial s 55 index 0) (spare : Option (Nat × Address))
    (known : s.readReg64 (.gpr 24) = spareAddress initial spare) :
    ∃ t, Replay initial.pc (returnPC initial) s (choiceTrace initial) t ∧ Cursor initial 58 t ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = addressResult initial (if any initial = 0#64 then none else spare.map Prod.fst) := by
  obtain ⟨zero, c56⟩ := ready.cursor.constantAt (j := 56) entry 0 0 (by decide) (by decide) rfl rfl
  let a := writeAt s 0 0 (sitePC initial.pc 56)
  have anyReg : a.readReg .W64 (.gpr 21) = any initial :=
    (write_other _ _ _ _ _ (by decide)).trans ready.fallback
  by_cases no : any initial = 0#64
  · have test : (a.readReg .W64 (.gpr 21) == 0#64) = true := by rw [anyReg, no]; rfl
    obtain ⟨branch, done⟩ := c56.cbzAt (j := 58) entry .W64 21 8 true rfl test rfl
    exact ⟨_, by simpa [choiceTrace, no, event] using zero.append branch, done, rfl, by simp [no, addressResult]; rfl⟩
  · have test : (a.readReg .W64 (.gpr 21) == 0#64) = false := by rw [anyReg]; exact beq_eq_false_iff_ne.mpr no
    obtain ⟨branch, c57⟩ := c56.cbzAt (j := 57) entry .W64 21 8 false rfl test rfl
    obtain ⟨pick, done⟩ := c57.moveAt (j := 58) entry 0 24 (by decide) (by decide) rfl rfl
    refine ⟨_, by simpa [choiceTrace, no, event] using zero.append (branch.append pick), done, rfl, ?_⟩
    rw [if_neg no]
    have last : (a.setPC (sitePC initial.pc 57)).readReg64 (.gpr 24) = spareAddress initial spare :=
      (write_other s 0 24 _ _ (by decide)).trans known
    exact (write_same _ _ _ _ (by decide)).trans last

end Discv5.ChallengeFind.ARM64
