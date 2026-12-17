import ImportedProofs.Discv5Timers.ARM64Eligible
import ImportedProofs.Discv5Timers.Choice

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Chosen (s t : State) (next : Word) : Prop where
  memory : t.mem = s.mem
  stackEq : t.sp = s.sp
  stateEq : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  slotEq : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  countEq : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  nowEq : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  bestEq : t.readReg64 (.gpr 23) = next
  scratchEq : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

def preferenceTrace (base table : Word) (i : Input) (j : Nat) : List Access :=
  match oldest i j with
  | none => firstChoiceTrace base ++ rememberTrace base
  | some k =>
    let head := firstChoiceTrace base ++ (previousTrace base (entryAt table 448 k + 128) ++ noEarlierTrace base)
    if earlier i j k then head ++ rememberTrace base else head

def preferenceState (base table : Word) (i : Input) (j : Nat) (s : State) :=
  match oldest i j with
  | none => rememberState base (firstChoiceState base 0 s)
  | some k =>
    let t := firstChoiceState base (entryAt table 448 k) s
    let u := noEarlierState base (i.peer j).check (i.peer k).check (previousState base (i.peer k).check t)
    if earlier i j k then rememberState base u else u

theorem prefer_run {initial s : State} {table : Word} {i : Input} {j : Nat}
    (entry : SaveEntry initial) (cur : Cursor initial 46 s)
    (ptr : s.readReg64 (.gpr 20) = entryAt table 448 j)
    (winner : s.readReg64 (.gpr 23) = bestBefore i table j)
    (clock : s.readReg64 (.gpr 9) = (i.peer j).check) (due : (i.peer j).due i.now)
    (valid : ∀ k < j, entryAt table 448 k ≠ 0)
    (time : ∀ k, oldest i j = some k → s.mem.read64 (entryAt table 448 k + 128) = (i.peer k).check)
    (grant : ∀ k < j, s.mem.canRead (entryAt table 448 k + 128) 8 = true) :
    let t := preferenceState initial.pc table i j s
    Replay initial.pc (continuation initial) s (preferenceTrace initial.pc table i j) t ∧
    Cursor initial 51 t ∧
    Chosen s t (bestBefore i table (j+1)) := by
  unfold preferenceState preferenceTrace
  unfold bestBefore at winner
  cases hit : oldest i j with
  | none =>
    rw [hit,bestAddress] at winner
    obtain ⟨r,c⟩ := firstChoice_run entry cur winner
    rw [first_case,if_pos rfl] at c
    obtain ⟨m,d⟩ := remember_run entry c
    rw [choose_first table due hit]
    exact ⟨r.append m,d,rfl,rfl,rfl,rfl,rfl,rfl,ptr,rfl⟩
  | some k =>
    have lt := previous_small hit
    rw [hit,bestAddress] at winner
    obtain ⟨r,c⟩ := firstChoice_run entry cur winner
    rw [first_case,if_neg (valid k lt)] at c
    obtain ⟨u,d⟩ := previous_run entry c (congrArg (· + 128#64) winner) (time k hit) (grant k lt)
    obtain ⟨v,e⟩ := noEarlier_run (endAt := (i.peer k).check) entry d clock rfl
    have head := r.append (u.append v)
    rw [prefer_case] at e
    dsimp only
    by_cases better : earlier i j k
    · rw [if_pos better] at e
      rw [if_pos better,if_pos better,choose_earlier table due hit better]
      obtain ⟨m,h⟩ := remember_run entry e
      exact ⟨head.append m,h,rfl,rfl,rfl,rfl,rfl,rfl,ptr,rfl⟩
    · rw [if_neg better] at e
      rw [if_neg better,if_neg better,keep_old table due hit better]
      exact ⟨head,e,rfl,rfl,rfl,rfl,rfl,rfl,winner,rfl⟩

end Discv5.Timers.ARM64
