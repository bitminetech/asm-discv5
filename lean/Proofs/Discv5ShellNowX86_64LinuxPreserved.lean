import Proofs.Discv5ShellNowX86_64LinuxGrants

namespace Discv5.ShellNow.X86_64.Linux
open X86 Discv5.Baseline
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Untouched (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r11, .rsp] → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

theorem Untouched.trans {s t u : Cpu} (a : Untouched s t) (b : Untouched t u) : Untouched s u := by
  obtain ⟨ar, ad, af, ag, ax, ac, am⟩ := a
  obtain ⟨br, bd, bf, bg, bx, bc, bm⟩ := b
  exact ⟨fun r hr => (br r hr).trans (ar r hr), bd.trans ad, bf.trans af, bg.trans ag,
    bx.trans ax, bc.trans ac, bm.trans am⟩

theorem clock_untouched (c : ClockCompletion) (s : Cpu) : Untouched s (completeClock c s) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [completeClock, Regs.get]

private theorem untouched0 (insn : Instr) (s : Cpu) (native : instruction ⟨0, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched1 (insn : Instr) (s : Cpu) (native : instruction ⟨1, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched

  rw [step_mov_reg_imm (len := 5) .d .rdi 1#64 live]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Regs.set, Regs.get]

private theorem untouched2 (insn : Instr) (s : Cpu) (native : instruction ⟨2, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched3 (insn : Instr) (s : Cpu) (native : instruction ⟨3, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched

  rw [step_mov_reg_imm (len := 5) .d .rax 228#64 live]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Regs.set, Regs.get]

private theorem untouched5 (insn : Instr) (s : Cpu) (native : instruction ⟨5, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched6 (insn : Instr) (s : Cpu) (native : instruction ⟨6, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched7 (insn : Instr) (s : Cpu) (native : instruction ⟨7, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched8 (insn : Instr) (s : Cpu) (native : instruction ⟨8, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  by_cases branch : Cc.ne.eval s.flags = true <;>
    by_cases target : canonical (s.rip + 2#64 + 27#64) = true <;>
    simp [Untouched, step, live, Cpu.stopped, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
      branch, target]

private theorem untouched9 (insn : Instr) (s : Cpu) (native : instruction ⟨9, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched10 (insn : Instr) (s : Cpu) (native : instruction ⟨10, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched11 (insn : Instr) (s : Cpu) (native : instruction ⟨11, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched12 (insn : Instr) (s : Cpu) (native : instruction ⟨12, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched

  rw [step_mov_reg_imm (len := 6) .d .r8 1000000#64 live]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Regs.set, Regs.get]

private theorem untouched13 (insn : Instr) (s : Cpu) (native : instruction ⟨13, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched14 (insn : Instr) (s : Cpu) (native : instruction ⟨14, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched15 (insn : Instr) (s : Cpu) (native : instruction ⟨15, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

private theorem untouched16 (insn : Instr) (s : Cpu) (native : instruction ⟨16, by decide⟩ = .user insn)
    (live : s.ms = none) : Untouched s (step insn s) := by
  simp [instruction, instructions, Fin.ofNat] at native
  subst insn
  unfold Untouched
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.mdHi,
    Cpu.setMdPair, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.mulFlags, Flags.sub, Flags.add, Flags.logic, Flags.divFlags, Flags.fromResult, Flags.allSixUndef, Cpu.setRipChecked, Cpu.halt]
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set, Flags.divFlags, Flags.allSixUndef])
  all_goals try (constructor <;> simp_all [Flags.fromResult, Flags.allSixUndef])
  all_goals try (intro r; cases r <;> simp_all [Cpu.halt, Regs.get, Regs.set])
  all_goals try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Regs.get, Regs.set])

theorem instruction_untouched (i : Slot) (insn : Instr) (s : Cpu)
    (native : instruction i = .user insn) (live : s.ms = none) : Untouched s (step insn s) := by
  rcases i with ⟨n, bound⟩
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases options with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst n
  · exact untouched0 insn s native live
  · exact untouched1 insn s native live
  · exact untouched2 insn s native live
  · exact untouched3 insn s native live
  · simp [instruction, instructions, Fin.ofNat] at native
  · exact untouched5 insn s native live
  · exact untouched6 insn s native live
  · exact untouched7 insn s native live
  · exact untouched8 insn s native live
  · exact untouched9 insn s native live
  · exact untouched10 insn s native live
  · exact untouched11 insn s native live
  · exact untouched12 insn s native live
  · exact untouched13 insn s native live
  · exact untouched14 insn s native live
  · exact untouched15 insn s native live
  · exact untouched16 insn s native live

theorem Replay.untouched {c : ClockCompletion} {base stack stop : Val}
    {s t : Cpu} {trace : List Observation} (execution : Replay c base stack stop s trace t) : Untouched s t := by
  induction execution with
  | done => exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ordinary i insn live running pc localStep bytes decoded retired tail ih =>
    have native : instruction i = .user insn := by
      rw [bytes, image_decode] at decoded
      exact Option.some.inj decoded
    rw [← retired] at ih
    exact (instruction_untouched i insn _ native live).trans ih
  | clock live running pc bytes decoded number clockId buffer tail ih =>
    exact (clock_untouched _ _).trans ih

theorem abi_proof : requirements.abi := by
  intro g c s t events entry complete
  have untouched := complete.1.untouched
  have verified := run entry c
  obtain ⟨same, _⟩ := complete.1.unique verified.1 complete.2 verified.2
  subst t
  refine ⟨?_, ?_, ?_, untouched.1⟩
  · cases c with
    | sample sample saved => exact (success_returned entry sample saved).2.2.2.1
    | error errno positive bounded writes saved =>
      exact (error_returned entry (.error errno positive bounded writes saved)
        (errorNonzero errno positive bounded)).2.2.2.1
  · exact complete.2
  · cases c with
    | sample sample saved => exact (success_returned entry sample saved).2.2.1
    | error errno positive bounded writes saved =>
      exact (error_returned entry (.error errno positive bounded writes saved)
        (errorNonzero errno positive bounded)).2.2.1

theorem effects_proof : requirements.effects := by
  intro g c s t events entry complete
  have u := complete.1.untouched
  refine ⟨?_, u.2⟩
  have verified := run entry c
  obtain ⟨_, trace⟩ := complete.1.unique verified.1 complete.2 verified.2
  rw [trace]
  exact trace_calls entry c

end Discv5.ShellNow.X86_64.Linux
