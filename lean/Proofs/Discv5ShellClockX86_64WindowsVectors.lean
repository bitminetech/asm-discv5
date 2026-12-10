import Proofs.Discv5ShellClockX86_64WindowsAmbient

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def XmmSame (s t : Cpu) : Prop := t.xmm = s.xmm

theorem native_vectors (i : Slot) (s : Cpu) (live : s.ms = none) : XmmSame s (step (instruction i) s) := by
  rcases i with ⟨n, bound⟩
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instruction, bytesAt, image, offsets, widths, decode, XmmSame, step, live, Cpu.stopped,
      wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit,
      Oracle.draw, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset,
      Flags.sub, Flags.add, Flags.logic, Flags.fromResult, Cpu.setRipChecked, Cpu.halt] <;>
    try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult])
  all_goals split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]



def VectorSaved (s t : Cpu) : Prop :=
  ∀ r : XmmReg, r ∈ [.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15] → t.xmm.get r = s.xmm.get r

theorem VectorSaved.trans {s t u : Cpu} (a : VectorSaved s t) (b : VectorSaved t u) : VectorSaved s u :=
  fun r h => (b r h).trans (a r h)

theorem import_vectors (s : Cpu) (live : s.ms = none) : XmmSame s (step importInstruction s) := by
  simp [importInstruction, XmmSame, step, live, Cpu.stopped, Cpu.setRip, Cpu.setRipChecked,
    Cpu.readOperand, Cpu.readMem, Cpu.halt, Ea.addr, Ea.offset]
  split <;> simp_all [Cpu.halt, Cpu.setRipChecked]

theorem random_vectors (r : RandomCompletion) (s : Cpu) : VectorSaved s (r.finish s) := by
  intro reg allowed
  cases reg <;> simp_all [RandomCompletion.finish, Xmms.get]

theorem Replay.vectors {r : RandomCompletion} {api base stop dest : Val} {s t : Cpu}
    {events : List Observation} (run : Replay r api base stop dest s events t) : VectorSaved s t := by
  induction run with
  | done => exact fun _ _ => rfl
  | ordinary i insn live _ _ _ bytes decoded retired tail ih =>
    have eq : instruction i = insn := by
      rw [bytes, image_decode i] at decoded
      exact Option.some.inj decoded
    subst insn
    rw [← retired] at ih
    have same := native_vectors i _ live
    exact (show VectorSaved _ _ from fun reg _ => congrArg (fun x => x.get reg) same).trans ih
  | loader live _ _ _ _ retired tail ih =>
    rw [← retired] at ih
    have same := import_vectors _ live
    exact (show VectorSaved _ _ from fun reg _ => congrArg (fun x => x.get reg) same).trans ih
  | system _ _ _ _ tail ih => exact (random_vectors _ _).trans ih

theorem completed_vectors {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) : VectorSaved s t := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    have childABI := checked.abi g clockAPI clock (childEntry s) _ _ (child_entry entry) called
    exact before.vectors.trans ((show VectorSaved _ _ from childABI.2.2.2.2.1).trans after.vectors)

theorem completed_saved {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) : Saved s t := by
  have saved := (completed_properties entry clock r checked run).2.2.2.1
  have h0 := saved 0 (by decide)
  have h1 := saved 1 (by decide)
  have h2 := saved 2 (by decide)
  have h3 := saved 3 (by decide)
  have h4 := saved 4 (by decide)
  have h5 := saved 5 (by decide)
  have extra := completed_extra entry clock r checked run
  refine ⟨?_, completed_vectors entry clock r checked run⟩
  intro reg permitted
  cases reg <;> simp_all [Discv5.Bucket.X86_64.spillRegister, Regs.get, Extra]

theorem completed_abi {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu} (entry : Entry g clockAPI rngAPI s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock r t trace) :
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Saved s t ∧ Ambient s t := by
  have p := completed_properties entry clock r checked run
  exact ⟨p.2.1, p.2.2.1, completed_saved entry clock r checked run, completed_ambient entry clock r checked run⟩

end Discv5.ShellClock.X86_64.Windows
