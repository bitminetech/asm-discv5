import Proofs.Discv5ShellClockX86_64LinuxProgress

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u := by
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem native_ambient (i : Slot) (insn : Instr) (s : Cpu) (native : instruction i = .user insn)
    (live : s.ms = none) : Ambient s (step insn s) := by
  rcases i with ⟨n, bound⟩
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instruction, instructions, Fin.ofNat] at native <;> subst insn <;>
    simp [Ambient, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.sub, Flags.add, Flags.logic, Flags.fromResult,
      Cpu.setRipChecked, Cpu.halt] <;>
    try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult])
  all_goals split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]

theorem Replay.ambient {r : RandomCompletion} {base stop dest : Val} {s t : Cpu}
    {events : List Observation} (run : Replay r base stop dest s events t) : Ambient s t := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ordinary i insn live _ _ _ bytes decoded retired tail ih =>
    have native : instruction i = .user insn := by
      have image := image_decode i
      rw [bytes, image] at decoded
      exact Option.some.inj decoded
    rw [← retired] at ih
    exact (native_ambient i insn _ native live).trans ih
  | random _ _ _ _ _ _ _ _ _ tail ih =>
    exact (show Ambient _ _ from ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ih

theorem completed_ambient {g : Grants} {s t : Cpu} (entry : Entry g s)
    (clock : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (r : RandomCompletion)
    {trace : Transcript} (run : Completed s clock r t trace) : Ambient s t := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
    have effects := X86_64.Linux.discv5_shell_now.equal.effects g clock _ _ _ (child_entry entry) called
    have child : Ambient (childEntry s) _ := ⟨effects.2.1, effects.2.2.1, effects.2.2.2.1,
      effects.2.2.2.2.1, effects.2.2.2.2.2.1, effects.2.2.2.2.2.2⟩
    exact before.ambient.trans (child.trans after.ambient)

end Discv5.ShellClock.X86_64.Linux
