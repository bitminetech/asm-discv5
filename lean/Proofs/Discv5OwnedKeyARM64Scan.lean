import Proofs.Discv5OwnedKeyARM64Probe

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def candidate (i : Nat) : Candidate := ⟨i % 6, Nat.mod_lt _ (by decide)⟩

def scanTrace (s : State) (index : Nat) : Nat → List Access
  | 0 => [event s.pc 24]
  | n + 1 =>
    probeTrace s (candidate index) ++
      if hit s (candidate index) then []
      else [event s.pc 21, event s.pc 22, event s.pc 23] ++ scanTrace s (index + 1) n

def scanHit (s : State) (index : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => hit s (candidate index) || scanHit s (index + 1) n

theorem result_scan (s : State) : result s = if scanHit s 0 6 then 1 else 0 := by
  unfold result reference
  rw [← keys_match_table]
  rfl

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
  (writeAt s 22 (counter - 1#64) (sitePC base 23)).setPState (AddWithCarry64 counter (~~~1#64) true).2

private theorem decrementAt {initial s : State} (entry : Entry initial) (cursor : Cursor initial 22 s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 22] (decrementState initial.pc s) ∧
      Cursor initial 23 (decrementState initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[22]! s = decrementState initial.pc s := by
    change ((s.writeReg64 (.gpr 22) (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).2).advancePC = _
    rw [sub_exact]
    change ((s.writeReg64 (.gpr 22) (s.readReg64 (.gpr 22) - 1#64)).setPState _).setPC (s.pc + 4#64) = _
    rw [cursor.pc, site_add _ 22 23 4#64 rfl]
    rfl
  have observe_pc : observe s instructions[22]! = event initial.pc 22 :=
    congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc
  have writeFrame := core_write s 22 (s.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 23) (by decide)
  refine ⟨cursor.instruction entry effect observe_pc, rfl, cursor.live, cursor.mem, cursor.sp,
    cursor.frame.trans ?_⟩
  exact ⟨writeFrame.ambient, writeFrame.registers⟩

private theorem shift_row (s : State) (i : Nat) :
    rowAddress s i + 2#64 = rowAddress s (i + 1) := by
  unfold rowAddress
  rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  congr 2

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advance_scan {initial s : State} (entry : Entry initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ 6) (ready : LoopState initial s 21 index (remaining + 1)) :
    ∃ t, Replay initial.pc (returnPC initial) s
      [event initial.pc 21, event initial.pc 22, event initial.pc 23] t ∧
      LoopState initial t (if remaining = 0 then 24 else 11) (index + 1) remaining := by
  obtain ⟨h21, c22⟩ := ready.cursor.addAt (j := 22) entry 21 21 2 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := decrementAt entry c22
  let added := writeAt s 21 (s.readReg64 (.gpr 21) + 2#64) (sitePC initial.pc 22)
  let dropped := decrementState initial.pc added
  have stored : dropped.readReg64 (.gpr 22) = BitVec.ofNat 64 remaining := by
    change (writeAt added 22 (added.readReg64 (.gpr 22) - 1#64) (sitePC initial.pc 23)).readReg64 (.gpr 22) = _
    rw [write_same _ _ _ _ (by decide)]
    change s.readReg64 (.gpr 22) - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.readReg64 (.gpr 21) = rowAddress initial (index + 1) := by
    change s.readReg64 (.gpr 21) + 2#64 = _
    rw [ready.row, shift_row]
  have zeroFlag : dropped.pstate.z = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    change (AddWithCarry64 (s.readReg64 (.gpr 22)) (~~~1#64) true).2.z = _
    rw [Discv5.IPLAN.ARM64.cmp64_eq, ready.count]
  by_cases last : remaining = 0
  · have branch : ConditionHolds .NE dropped.pstate = false := by
      change (!dropped.pstate.z) = false
      rw [zeroFlag, last]
      rfl
    obtain ⟨h23, c24⟩ := c23.condAt (j := 24) entry .NE (-48#64) false rfl branch rfl
    exact ⟨_, (h21.append h22).append h23, by
      rw [if_pos last]
      exact ⟨c24, ready.key, ready.length, moved, stored⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : ConditionHolds .NE dropped.pstate = true := by
      change (!dropped.pstate.z) = true
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h23, c11⟩ := c23.condAt (j := 11) entry .NE (-48#64) true rfl branch rfl
    exact ⟨_, (h21.append h22).append h23, by
      rw [if_neg last]
      exact ⟨c11, ready.key, ready.length, moved, stored⟩⟩

theorem scan {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ 6 →
    LoopState initial s 11 index (remaining + 1) →
    ∃ t, Replay initial.pc (returnPC initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 25 t ∧ t.readReg64 .x0 = if scanHit initial index (remaining + 1) then 1 else 0 := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    let i := candidate index
    have eq : i.val = index := Nat.mod_eq_of_lt (by omega)
    have ready' : LoopState initial s 11 i.val (0 + 1) := eq.symm ▸ ready
    obtain ⟨mid, first, result⟩ := probe callee entry i ready'
    cases h : hit initial i
    · simp only [h, Bool.false_eq_true, if_false, eq] at result
      obtain ⟨after, advance, next⟩ := advance_scan entry bound result
      obtain ⟨exit, cursor⟩ := next.cursor.constantAt (j := 25) entry 0 0 (by decide) (by decide) rfl rfl
      have path := first.append (advance.append exit)
      refine ⟨_, ?_, cursor, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, Bool.false_eq_true, if_false,
          event, List.cons_append, List.nil_append, List.append_assoc] using path
      · simp only [scanHit, ← show i = candidate index from rfl, h, Bool.false_or, Bool.false_eq_true, if_false]
        rfl
    · simp only [h, if_true] at result
      refine ⟨mid, ?_, result.1, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, if_true, List.append_nil] using first
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.true_or, if_true] using result.2
  | succ n ih =>
    intro index s bound ready
    let i := candidate index
    have eq : i.val = index := Nat.mod_eq_of_lt (by omega)
    have ready' : LoopState initial s 11 i.val (n + 1 + 1) := eq.symm ▸ ready
    obtain ⟨mid, first, result⟩ := probe callee entry i ready'
    cases h : hit initial i
    · simp only [h, Bool.false_eq_true, if_false, eq] at result
      obtain ⟨after, advance, next⟩ := advance_scan entry bound result
      obtain ⟨t, rest, cursor, value⟩ := ih (index + 1) after (by omega) next
      have path := first.append (advance.append rest)
      refine ⟨t, ?_, cursor, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, Bool.false_eq_true, if_false,
          List.append_assoc] using path
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.false_or] using value
    · simp only [h, if_true] at result
      refine ⟨mid, ?_, result.1, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, if_true, List.append_nil] using first
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.true_or, if_true] using result.2

end Discv5.OwnedKey.ARM64
