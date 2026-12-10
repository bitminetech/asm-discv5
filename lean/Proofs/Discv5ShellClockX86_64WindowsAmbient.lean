import Proofs.Discv5ShellClockX86_64WindowsPeer

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u := by
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem native_ambient (i : Slot) (s : Cpu) (live : s.ms = none) : Ambient s (step (instruction i) s) := by
  rcases i with ⟨n, bound⟩
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instruction, bytesAt, image, offsets, widths, decode, Ambient, step, live, Cpu.stopped,
      wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit,
      Oracle.draw, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset,
      Flags.sub, Flags.add, Flags.logic, Flags.fromResult, Cpu.setRipChecked, Cpu.halt] <;>
    try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult])
  all_goals split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]

def Extra (s t : Cpu) : Prop := t.regs.rsi = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi

theorem Extra.trans {s t u : Cpu} (a : Extra s t) (b : Extra t u) : Extra s u :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem native_extra (i : Slot) (s : Cpu) (live : s.ms = none) : Extra s (step (instruction i) s) := by
  rcases i with ⟨n, bound⟩
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instruction, bytesAt, image, offsets, widths, decode, Extra, step, live, Cpu.stopped,
      wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit,
      Oracle.draw, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset,
      Flags.sub, Flags.add, Flags.logic, Flags.fromResult, Cpu.setRipChecked, Cpu.halt] <;>
    try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult])
  all_goals split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]


theorem import_ambient (s : Cpu) (live : s.ms = none) : Ambient s (step importInstruction s) := by
  simp [importInstruction, Ambient, step, live, Cpu.stopped, Cpu.setRip, Cpu.setRipChecked,
    Cpu.readOperand, Cpu.readMem, Cpu.halt, Ea.addr, Ea.offset]
  split <;> simp_all [Cpu.halt, Cpu.setRipChecked]

theorem random_ambient (r : RandomCompletion) (s : Cpu) : Ambient s (r.finish s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (((s.mxcsr &&& 0xffffffc0#32) ||| (r.mxcsr &&& 0x3f#32)) &&& 0xffffffc0#32) = _
  simp [BitVec.and_or_distrib_right, BitVec.and_assoc]

theorem Replay.ambient {r : RandomCompletion} {api base stop dest : Val} {s t : Cpu}
    {events : List Observation} (run : Replay r api base stop dest s events t) : Ambient s t := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl, rfl⟩
  | ordinary i insn live _ _ _ bytes decoded retired tail ih =>
    have eq : instruction i = insn := by
      rw [bytes, image_decode i] at decoded
      exact Option.some.inj decoded
    subst insn
    rw [← retired] at ih
    exact (native_ambient i _ live).trans ih
  | loader live _ _ _ _ retired tail ih =>
    rw [← retired] at ih
    exact (import_ambient _ live).trans ih
  | system _ _ _ _ tail ih => exact (random_ambient _ _).trans ih

theorem completed_ambient {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) : Ambient s t := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    have childABI := checked.abi g clockAPI clock (childEntry s) _ _ (child_entry entry) called
    have child : Ambient (childEntry s) _ := ⟨childABI.2.2.2.2.2.1, childABI.2.2.2.2.2.2.1,
      childABI.2.2.2.2.2.2.2.1, childABI.2.2.2.2.2.2.2.2⟩
    exact before.ambient.trans (child.trans after.ambient)

theorem import_extra (s : Cpu) (live : s.ms = none) : Extra s (step importInstruction s) := by
  simp [importInstruction, Extra, step, live, Cpu.stopped, Cpu.setRip, Cpu.setRipChecked,
    Cpu.readOperand, Cpu.readMem, Cpu.halt, Ea.addr, Ea.offset]
  split <;> simp_all [Cpu.halt, Cpu.setRipChecked]

theorem Replay.extra {r : RandomCompletion} {api base stop dest : Val} {s t : Cpu}
    {events : List Observation} (run : Replay r api base stop dest s events t) : Extra s t := by
  induction run with
  | done => exact ⟨rfl, rfl⟩
  | ordinary i insn live _ _ _ bytes decoded retired tail ih =>
    have eq : instruction i = insn := by
      rw [bytes, image_decode i] at decoded
      exact Option.some.inj decoded
    subst insn
    rw [← retired] at ih
    exact (native_extra i _ live).trans ih
  | loader live _ _ _ _ retired tail ih =>
    rw [← retired] at ih
    exact (import_extra _ live).trans ih
  | system _ _ _ _ tail ih => exact (show Extra _ _ from ⟨rfl, rfl⟩).trans ih

theorem completed_extra {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) : Extra s t := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    have childABI := checked.abi g clockAPI clock (childEntry s) _ _ (child_entry entry) called
    have c1 := childABI.2.2.2.1 .rsi (by simp)
    have c2 := childABI.2.2.2.1 .rdi (by simp)
    exact before.extra.trans ((show Extra _ _ from ⟨c1, c2⟩).trans after.extra)

end Discv5.ShellClock.X86_64.Windows
