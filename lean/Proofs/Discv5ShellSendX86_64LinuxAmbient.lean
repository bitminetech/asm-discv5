import Proofs.Discv5ShellSendX86_64LinuxContract

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def Ambient (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

theorem Ambient.refl (s : Cpu) : Ambient s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem user_ambient (i : Site) (instr : Instr) (s : Cpu)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  rcases i with ⟨n, bound⟩
  change n < 46 at bound
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases code
  all_goals
    simp [Ambient, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.sub, Flags.add, Flags.logic, Flags.fromResult,
      Cpu.setRipChecked, Cpu.halt, memoryOperand, leaOp, Flags.neg]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]) | rfl)

theorem child_instruction_ambient (s : Cpu) (live : s.ms = none) (instr : Instr) (bytes : List UInt8)
    (decoded : Discv5.ShellSockaddr.X86_64.decode bytes = some instr) : Ambient s (step instr s) := by
  unfold Discv5.ShellSockaddr.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    simp [Ambient, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Flags.sub, Flags.add, Flags.logic, Flags.fromResult,
      Cpu.setRipChecked, Cpu.halt, Discv5.ShellSockaddr.X86_64.cmp, Discv5.ShellSockaddr.X86_64.branch,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.setLength,
      Discv5.ShellSockaddr.X86_64.memory, Flags.rotFlags]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, Flags.fromResult]) | rfl)

  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all

theorem child_ambient {s t : Cpu} {base stop events}
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux base stop s events t) : Ambient s t := by
  induction run with
  | returned => exact .refl _
  | @next s final instr tail live away fetched suffix ih =>
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact (child_instruction_ambient s live instr _ fetched).trans ih
    · cases fetched

theorem Replay.ambient {c base stop s t trace effects}
    (run : Replay c base stop s trace effects t) : Ambient s t := by
  induction run with
  | done => exact .refl _
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    rw [bytes] at decoded
    exact (retired ▸ user_ambient i instr _ decoded live).trans ih
  | child pc running reached tail ih =>
    exact (child_ambient reached).trans ih
  | syscall live running pc bytes decoded tail ih =>
    exact (show Ambient _ _ from ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ih

end Discv5.ShellSend.X86_64.Linux
