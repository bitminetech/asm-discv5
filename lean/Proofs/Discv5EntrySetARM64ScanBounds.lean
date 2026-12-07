import Proofs.Discv5EntrySetARM64Operations
import Proofs.Discv5EntrySetARM64KeyStep

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (eval_compare writeAt)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

theorem compare_at {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (lhs rhs : BitVec 5) (op : instructions[i.val]! = Discv5.Model.MsgField.ARM64.compare lhs rhs)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i]
      ((s.setPState (compareFlags (s.readReg64 (.gpr lhs)) (s.readReg64 (.gpr rhs)))).setPC
        (sitePC initial.pc next)) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState (compareFlags (s.readReg64 (.gpr lhs)) (s.readReg64 (.gpr rhs)))).setPC
        (sitePC initial.pc next) := by
    rw [op]
    change execInstWithSvc noSyscalls (Discv5.Model.MsgField.ARM64.compare lhs rhs) s = _
    rw [eval_compare]
    change (s.setPState _).setPC (s.pc + 4#64) = _
    rw [pc, advance]
  have retired := retire_body entry i loaded live pc effect
  rw [op] at retired
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, none, none⟩] _ at retired
  rwa [pc] at retired

def keyCursor (s : State) : Nat := (s.readReg64 (.gpr 13)).toNat
def oldKeyLength (s : State) : Nat := (s.readReg64 (.gpr 11)).toNat
def newKeyLength (s : State) : Nat := (s.readReg64 (.gpr 21)).toNat

/-- The byte loads are reached only if the index lies inside both keys.
When the old length is exhausted a separate comparison distinguishes equal
keys from a strict prefix of the incoming key. -/
theorem key_bounds {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 23) :
    let left := (s.setPState (compareFlags (s.readReg64 (.gpr 13)) (s.readReg64 (.gpr 11)))).setPC
      (sitePC initial.pc 24)
    let right := (left.setPState (compareFlags (s.readReg64 (.gpr 13)) (s.readReg64 (.gpr 21)))).setPC
      (sitePC initial.pc 26)
    if oldKeyLength s ≤ keyCursor s then
      Replay initial.pc (continuation initial) s [marked initial 23, marked initial 24]
        (left.setPC (sitePC initial.pc 34))
    else
      Replay initial.pc (continuation initial) s ([23,24,25,26].map (marked initial))
        (right.setPC (sitePC initial.pc (if newKeyLength s ≤ keyCursor s then 41 else 27))) := by
  let left := (s.setPState (compareFlags (s.readReg64 (.gpr 13)) (s.readReg64 (.gpr 11)))).setPC
      (sitePC initial.pc 24)
  let proceed := left.setPC (sitePC initial.pc 25)
  let right := (left.setPState (compareFlags (s.readReg64 (.gpr 13)) (s.readReg64 (.gpr 21)))).setPC
      (sitePC initial.pc 26)
  have compareLeft := compare_at (i := 23) (next := 24) entry loaded live pc 13 11 rfl
    (site_add _ _ _ _ (by decide))
  have branchLeft := retire_branch (u := left) entry loaded live 24 34 25 rfl .CS 40 rfl
    (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
  have condLeft : ConditionHolds .CS left.pstate = decide (oldKeyLength s ≤ keyCursor s) :=
    compare_carry _ _
  rw [condLeft] at branchLeft
  by_cases enough : oldKeyLength s ≤ keyCursor s
  · rw [if_pos enough]
    simp only [enough, decide_true, if_true] at branchLeft
    exact compareLeft.append branchLeft
  · rw [if_neg enough]
    simp only [enough, decide_false, Bool.false_eq_true, if_false] at branchLeft
    have compareRight := compare_at (s := proceed) (i := 25) (next := 26) entry loaded live rfl 13 21 rfl
      (site_add _ _ _ _ (by decide))
    have branchRight := retire_branch (u := right) entry loaded live 26 41 27 rfl .CS 60 rfl
      (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
    have condRight : ConditionHolds .CS right.pstate = decide (newKeyLength s ≤ keyCursor s) :=
      compare_carry _ _
    rw [condRight] at branchRight
    simpa only [decide_eq_true_eq] using
      compareLeft.append (branchLeft.append (compareRight.append branchRight))

theorem finished_key {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 34) :
    let flags := compareFlags (s.readReg64 (.gpr 11)) (s.readReg64 (.gpr 21))
    Replay initial.pc (continuation initial) s [marked initial 34, marked initial 35]
      ((s.setPState flags).setPC
        (sitePC initial.pc (if s.readReg64 (.gpr 11) = s.readReg64 (.gpr 21) then 57 else 36))) := by
  let flags := compareFlags (s.readReg64 (.gpr 11)) (s.readReg64 (.gpr 21))
  let b := (s.setPState flags).setPC (sitePC initial.pc 35)
  have cmp := compare_at (i := 34) (next := 35) entry loaded live pc 11 21 rfl (site_add _ _ _ _ (by decide))
  have branch := retire_branch (u := b) entry loaded live 35 57 36 rfl .EQ 88 rfl
    (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
  have when : ConditionHolds .EQ b.pstate =
    decide (s.readReg64 (.gpr 11) = s.readReg64 (.gpr 21)) := compare_zero _ _
  rw [when] at branch
  simpa only [decide_eq_true_eq] using cmp.append branch

end Discv5.EntrySet.ARM64
