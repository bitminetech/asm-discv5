import Proofs.Discv5TimersARM64Sweep
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

def notExpiredNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat < pos.toNat) then 27 else 21

def notExpiredState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (notExpiredNext pos endAt))

def notExpiredTrace (base : Address) := [mark base 19,mark base 20]

theorem notExpired_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 19 s) (count : s.readReg64 (.gpr 9) = pos)
    (bound : s.readReg64 (.gpr 22) = endAt) :
    Replay initial.pc (continuation initial) s (notExpiredTrace initial.pc) (notExpiredState initial.pc pos endAt s) ∧
      Cursor initial (notExpiredNext pos endAt) (notExpiredState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 20)
  have effect : (program initial.pc).evalInst instructions[19]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 22) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 19 20 _ rfl]
  have cmp := retire_at (current := s) entry 19 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(19 : Site).val]! = mark initial.pc 19 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[20]! t = notExpiredState initial.pc pos endAt s := by
    have high : ((compareFlags pos endAt).c && !(compareFlags pos endAt).z) = decide (endAt.toNat < pos.toNat) := by
      rw [compare_carry,compare_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      rw [← BitVec.toNat_inj]
      omega
    change (if (compareFlags pos endAt).c && !(compareFlags pos endAt).z then t.setPC (sitePC initial.pc 20 + (28))
      else t.setPC (sitePC initial.pc 20 + 4#64)) = _
    rw [high,site_edge _ 20 27 _ rfl,site_edge _ 20 21 _ rfl]
    change (if decide (endAt.toNat < pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold notExpiredState notExpiredNext
    split <;> rfl
  have branch := retire_at (current := t) entry 20 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def checkLaterNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat < pos.toNat) then 67 else 33

def checkLaterState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (checkLaterNext pos endAt))

def checkLaterTrace (base : Address) := [mark base 31,mark base 32]

theorem checkLater_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s) (count : s.readReg64 (.gpr 9) = pos)
    (bound : s.readReg64 (.gpr 22) = endAt) :
    Replay initial.pc (continuation initial) s (checkLaterTrace initial.pc) (checkLaterState initial.pc pos endAt s) ∧
      Cursor initial (checkLaterNext pos endAt) (checkLaterState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 32)
  have effect : (program initial.pc).evalInst instructions[31]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 22) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 31 32 _ rfl]
  have cmp := retire_at (current := s) entry 31 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(31 : Site).val]! = mark initial.pc 31 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[32]! t = checkLaterState initial.pc pos endAt s := by
    have high : ((compareFlags pos endAt).c && !(compareFlags pos endAt).z) = decide (endAt.toNat < pos.toNat) := by
      rw [compare_carry,compare_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      rw [← BitVec.toNat_inj]
      omega
    change (if (compareFlags pos endAt).c && !(compareFlags pos endAt).z then t.setPC (sitePC initial.pc 32 + (140))
      else t.setPC (sitePC initial.pc 32 + 4#64)) = _
    rw [high,site_edge _ 32 67 _ rfl,site_edge _ 32 33 _ rfl]
    change (if decide (endAt.toNat < pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold checkLaterState checkLaterNext
    split <;> rfl
  have branch := retire_at (current := t) entry 32 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def notDueNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat < pos.toNat) then 51 else 46

def notDueState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (notDueNext pos endAt))

def notDueTrace (base : Address) := [mark base 44,mark base 45]

theorem notDue_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s) (count : s.readReg64 (.gpr 9) = pos)
    (bound : s.readReg64 (.gpr 22) = endAt) :
    Replay initial.pc (continuation initial) s (notDueTrace initial.pc) (notDueState initial.pc pos endAt s) ∧
      Cursor initial (notDueNext pos endAt) (notDueState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 45)
  have effect : (program initial.pc).evalInst instructions[44]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 22) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 44 45 _ rfl]
  have cmp := retire_at (current := s) entry 44 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(44 : Site).val]! = mark initial.pc 44 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[45]! t = notDueState initial.pc pos endAt s := by
    have high : ((compareFlags pos endAt).c && !(compareFlags pos endAt).z) = decide (endAt.toNat < pos.toNat) := by
      rw [compare_carry,compare_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      rw [← BitVec.toNat_inj]
      omega
    change (if (compareFlags pos endAt).c && !(compareFlags pos endAt).z then t.setPC (sitePC initial.pc 45 + (24))
      else t.setPC (sitePC initial.pc 45 + 4#64)) = _
    rw [high,site_edge _ 45 51 _ rfl,site_edge _ 45 46 _ rfl]
    change (if decide (endAt.toNat < pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold notDueState notDueNext
    split <;> rfl
  have branch := retire_at (current := t) entry 45 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

def waitingNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat < pos.toNat) then 80 else 71

def waitingState (base pos endAt : Address) (s : State) :=
  (s.setPState (compareFlags pos endAt)).setPC (sitePC base (waitingNext pos endAt))

def waitingTrace (base : Address) := [mark base 69,mark base 70]

theorem waiting_run {initial s : State} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 69 s) (count : s.readReg64 (.gpr 9) = pos)
    (bound : s.readReg64 (.gpr 22) = endAt) :
    Replay initial.pc (continuation initial) s (waitingTrace initial.pc) (waitingState initial.pc pos endAt s) ∧
      Cursor initial (waitingNext pos endAt) (waitingState initial.pc pos endAt s) := by
  let t := (s.setPState (compareFlags pos endAt)).setPC (sitePC initial.pc 70)
  have effect : (program initial.pc).evalInst instructions[69]! s = t := by
    change (s.setPState (compareFlags (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 22) <<< (0 : Nat)))).setPC (s.pc + 4#64) = _
    rw [count,bound,BitVec.shiftLeft_zero,cur.pc,site_edge _ 69 70 _ rfl]
  have cmp := retire_at (current := s) entry 69 cur.image cur.live cur.pc effect
  rw [show observe s instructions[(69 : Site).val]! = mark initial.pc 69 from
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cur.pc] at cmp
  have jump : (program initial.pc).evalInst instructions[70]! t = waitingState initial.pc pos endAt s := by
    have high : ((compareFlags pos endAt).c && !(compareFlags pos endAt).z) = decide (endAt.toNat < pos.toNat) := by
      rw [compare_carry,compare_zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      rw [← BitVec.toNat_inj]
      omega
    change (if (compareFlags pos endAt).c && !(compareFlags pos endAt).z then t.setPC (sitePC initial.pc 70 + (40))
      else t.setPC (sitePC initial.pc 70 + 4#64)) = _
    rw [high,site_edge _ 70 80 _ rfl,site_edge _ 70 71 _ rfl]
    change (if decide (endAt.toNat < pos.toNat) then t.setPC _ else t.setPC _) = _
    unfold waitingState waitingNext
    split <;> rfl
  have branch := retire_at (current := t) entry 70 cur.image cur.live rfl jump
  exact ⟨cmp.append branch,rfl,cur.live,cur.image⟩

end Discv5.Timers.ARM64
