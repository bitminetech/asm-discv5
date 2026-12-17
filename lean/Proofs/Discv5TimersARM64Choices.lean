import Proofs.Discv5TimersARM64Checks
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)

def vacantTarget (answer : BitVec 8) : Site := if (answer == 0#8) then 27 else 18
def vacantTrace (base : Address) := [mark base 17]
def vacantState (base : Address) (answer : BitVec 8) (s : State) :=
  s.setPC (sitePC base (vacantTarget answer))

theorem vacant_run {initial s : State} {answer : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) (arg : s.readReg64 (.gpr 9) = answer.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (vacantTrace initial.pc) (vacantState initial.pc answer s) ∧
      Cursor initial (vacantTarget answer) (vacantState initial.pc answer s) := by
  let t := s
  have test : (s.readReg .W32 (.gpr 9) == 0#64) = (answer == 0#8) := by
    change (((((s.readReg64 (.gpr 9)).truncate 32).zeroExtend 64) == 0#64)) = _
    rw [arg]
    exact (by decide +kernel : ∀ v : BitVec 8, ((((v.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64)) = (v == 0#8)) answer
  have jump : (program initial.pc).evalInst instructions[17]! t = (vacantState initial.pc answer s) := by
    change (if s.readReg .W32 (.gpr 9) == 0#64 then t.setPC (s.pc + 40)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (vacantTarget answer))
    rw [test,cur.pc,site_edge _ 17 27 _ rfl,site_edge _ 17 18 _ rfl,vacantTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 17 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def isPendingTarget (answer : BitVec 8) : Site := if !(answer == 0#8) then 51 else 43
def isPendingTrace (base : Address) := [mark base 42]
def isPendingState (base : Address) (answer : BitVec 8) (s : State) :=
  s.setPC (sitePC base (isPendingTarget answer))

theorem isPending_run {initial s : State} {answer : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) (arg : s.readReg64 (.gpr 9) = answer.zeroExtend 64) :
    Replay initial.pc (continuation initial) s (isPendingTrace initial.pc) (isPendingState initial.pc answer s) ∧
      Cursor initial (isPendingTarget answer) (isPendingState initial.pc answer s) := by
  let t := s
  have test : ((s.readReg .W32 (.gpr 9) == 0#64) != true) = (!(answer == 0#8)) := by
    change (((((s.readReg64 (.gpr 9)).truncate 32).zeroExtend 64) == 0#64) != true) = _
    rw [arg]
    exact (by decide +kernel : ∀ v : BitVec 8, ((((v.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) != true) = (!(v == 0#8))) answer
  have jump : (program initial.pc).evalInst instructions[42]! t = (isPendingState initial.pc answer s) := by
    change (if (s.readReg .W32 (.gpr 9) == 0#64) != true then t.setPC (s.pc + 36)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (isPendingTarget answer))
    rw [test,cur.pc,site_edge _ 42 51 _ rfl,site_edge _ 42 43 _ rfl,isPendingTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 42 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def firstChoiceTarget (answer : Address) : Site := if (answer == 0#64) then 50 else 47
def firstChoiceTrace (base : Address) := [mark base 46]
def firstChoiceState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (firstChoiceTarget answer))

theorem firstChoice_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s) (arg : s.readReg64 (.gpr 23) = answer) :
    Replay initial.pc (continuation initial) s (firstChoiceTrace initial.pc) (firstChoiceState initial.pc answer s) ∧
      Cursor initial (firstChoiceTarget answer) (firstChoiceState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 23) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[46]! t = (firstChoiceState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 23) == 0#64 then t.setPC (s.pc + 16)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (firstChoiceTarget answer))
    rw [test,cur.pc,site_edge _ 46 50 _ rfl,site_edge _ 46 47 _ rfl,firstChoiceTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 46 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def noPeerTarget (answer : Address) : Site := if (answer == 0#64) then 67 else 55
def noPeerTrace (base : Address) := [mark base 54]
def noPeerState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (noPeerTarget answer))

theorem noPeer_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 54 s) (arg : s.readReg64 (.gpr 23) = answer) :
    Replay initial.pc (continuation initial) s (noPeerTrace initial.pc) (noPeerState initial.pc answer s) ∧
      Cursor initial (noPeerTarget answer) (noPeerState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 23) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[54]! t = (noPeerState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 23) == 0#64 then t.setPC (s.pc + 52)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (noPeerTarget answer))
    rw [test,cur.pc,site_edge _ 54 67 _ rfl,site_edge _ 54 55 _ rfl,noPeerTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 54 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def disabledTarget (answer : Address) : Site := if (answer == 0#64) then 80 else 69
def disabledTrace (base : Address) := [mark base 68]
def disabledState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (disabledTarget answer))

theorem disabled_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 68 s) (arg : s.readReg64 (.gpr 9) = answer) :
    Replay initial.pc (continuation initial) s (disabledTrace initial.pc) (disabledState initial.pc answer s) ∧
      Cursor initial (disabledTarget answer) (disabledState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 9) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[68]! t = (disabledState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 9) == 0#64 then t.setPC (s.pc + 48)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (disabledTarget answer))
    rw [test,cur.pc,site_edge _ 68 80 _ rfl,site_edge _ 68 69 _ rfl,disabledTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 68 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.Timers.ARM64
