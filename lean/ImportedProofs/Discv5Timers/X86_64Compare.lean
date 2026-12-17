import ImportedProofs.Discv5Timers.X86_64Eligible
import ImportedProofs.Discv5Timers.Choice

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Chosen (s t : Cpu) (next : Word) : Prop where
  memory : t.mem = s.mem
  stackEq : t.regs.rsp = s.regs.rsp
  stateEq : t.regs.rbx = s.regs.rbx
  slotEq : t.regs.rbp = s.regs.rbp
  countEq : t.regs.r12 = s.regs.r12
  nowEq : t.regs.r13 = s.regs.r13
  bestEq : t.regs.r14 = next
  scratchEq : t.regs.r15 = s.regs.r15

def preferenceTrace (base table : Word) (i : Input) (j : Nat) : List Access :=
  match oldest i j with
  | none => firstChoiceTrace base ++ rememberTrace base
  | some k =>
    let head := firstChoiceTrace base ++ noEarlierTrace base (entryAt table 448 k)
    if earlier i j k then head ++ rememberTrace base else head

def preferenceState (base table : Word) (i : Input) (j : Nat) (s : Cpu) :=
  match oldest i j with
  | none => rememberState base (firstChoiceState base 0 s)
  | some k =>
    let t := firstChoiceState base (entryAt table 448 k) s
    let u := noEarlierState base (i.peer j).check (i.peer k).check t
    if earlier i j k then rememberState base u else u

theorem prefer_run {initial s : Cpu} {table : Word} {i : Input} {j : Nat}
    (entry : SaveEntry initial) (cur : Cursor initial 39 s)
    (ptr : s.regs.rbp = entryAt table 448 j)
    (winner : s.regs.r14 = bestBefore i table j)
    (clock : s.regs.rax = (i.peer j).check) (due : (i.peer j).due i.now)
    (valid : ∀ k < j, entryAt table 448 k ≠ 0)
    (time : ∀ k, oldest i j = some k → s.mem.readSize .q (entryAt table 448 k + 128) = (i.peer k).check)
    (take : canonical (sitePC initial.rip 43) = true) (done : canonical (sitePC initial.rip 44) = true) :
    let t := preferenceState initial.rip table i j s
    Replay initial.rip (continuation initial) s (preferenceTrace initial.rip table i j) t ∧
    Cursor initial 44 t ∧
    Chosen s t (bestBefore i table (j+1)) := by
  unfold preferenceState preferenceTrace
  unfold bestBefore at winner
  cases hit : oldest i j with
  | none =>
    rw [hit,bestAddress] at winner
    obtain ⟨r,c⟩ := firstChoice_run entry cur winner take
    rw [first_case,if_pos rfl] at c
    obtain ⟨m,d⟩ := remember_run entry c
    rw [choose_first table due hit]
    exact ⟨r.append m,d,rfl,rfl,rfl,rfl,rfl,rfl,ptr,rfl⟩
  | some k =>
    have lt := previous_small hit
    rw [hit,bestAddress] at winner
    obtain ⟨r,c⟩ := firstChoice_run entry cur winner take
    rw [first_case,if_neg (valid k lt)] at c
    obtain ⟨v,e⟩ := noEarlier_run entry c clock winner (time k hit) done
    have head := r.append v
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

end Discv5.Timers.X86_64
