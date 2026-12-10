import Proofs.Discv5ShellClockX86_64WindowsChild

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)

set_option maxRecDepth 4096

def afterNops (base : Val) (s : Cpu) (n : Nat) : Cpu :=
  {s with rip := base + 27#64 + BitVec.ofNat 64 n}

def nopEvent (base : Val) (n : Nat) : Observation :=
  ⟨base + 27#64 + BitVec.ofNat 64 n, 1, none, none, none⟩

def nopTrace (base : Val) : Nat → List Observation
  | 0 => []
  | n + 1 => nopTrace base n ++ [nopEvent base n]

theorem nop_instruction (n : Nat) (h : n < 5) :
    instruction ⟨10 + n, by omega⟩ = ⟨.nop none, 1⟩ ∧ offsets[10 + n]! = 27 + n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem nop_step {g : Grants} {clockAPI rngAPI : Val} {initial s : Cpu}
    (e : Entry g clockAPI rngAPI initial) (random : RandomCompletion)
    (live : s.ms = none) (stable : CodeStable initial s) (n : Nat) (h : n < 5) :
    Replay random rngAPI initial.rip (continuation initial) (output initial)
      (afterNops initial.rip s n) [nopEvent initial.rip n] (afterNops initial.rip s (n+1)) := by
  let i : Slot := ⟨10 + n, by omega⟩
  have inst := (nop_instruction n h).1
  change instruction i = ⟨.nop none, 1⟩ at inst
  have pc : (afterNops initial.rip s n).rip = pcAt initial.rip i := by
    simp only [afterNops, pcAt, i, (nop_instruction n h).2]
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have outside : ¬ (text initial.rip).Contains (continuation initial) := e.returnOutside _ (by simp)
  obtain ⟨running, notAPI⟩ := slot_guards e i pc outside
  have same : CodeStable initial (afterNops initial.rip s n) := stable
  have next : step (instruction i) (afterNops initial.rip s n) = afterNops initial.rip s (n+1) := by
    rw [inst]
    simp [step, Cpu.stopped, live, afterNops, Cpu.setRip, BitVec.ofNat_add, BitVec.add_assoc]
  have run := userStep (t := afterNops initial.rip s (n+1)) (s := afterNops initial.rip s n) e random i live running notAPI same pc next
  rw [inst] at run
  simpa [observe, nopEvent, afterNops] using run

theorem nops {g : Grants} {clockAPI rngAPI : Val} {initial s : Cpu}
    (e : Entry g clockAPI rngAPI initial) (random : RandomCompletion)
    (live : s.ms = none) (stable : CodeStable initial s) (atPC : s.rip = initial.rip + 27#64)
    (n : Nat) (h : n ≤ 5) :
    Replay random rngAPI initial.rip (continuation initial) (output initial)
      s (nopTrace initial.rip n) (afterNops initial.rip s n) := by
  induction n with
  | zero =>
    have same : afterNops initial.rip s 0 = s := by
      simp only [afterNops, BitVec.add_zero]
      rw [← atPC]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (nop_step e random live stable n (by omega))

end Discv5.ShellClock.X86_64.Windows
