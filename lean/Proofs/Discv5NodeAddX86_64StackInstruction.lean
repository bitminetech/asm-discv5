import Proofs.Discv5NodeAddX86_64PlatformReplay

namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def writesStackRegister : Operand → Bool
  | .reg .rsp _ => true
  | _ => false

private theorem rsp_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).regs.rsp = if p then a.regs.rsp else b.regs.rsp := by split <;> rfl

private theorem register_not_rsp (rs : Regs) (r : GPR) (v : Val) (h : r ≠ .rsp) :
    (rs.set r v).rsp = rs.rsp := by cases r <;> simp_all [Regs.set]

private theorem setReg_rsp_other (s : Cpu) (size : Size) (r : GPR) (v : Val) (high : Bool)
    (h : r ≠ .rsp) : (s.setReg size r v high).regs.rsp = s.regs.rsp := by
  simp [Cpu.setReg, register_not_rsp, h]

private theorem writeOperand_rsp_other (s : Cpu) (size : Size) (nr : Val) (dst : Operand)
    (v : Val) (h : (!writesStackRegister dst) = true) :
    (s.writeOperand size nr dst v).regs.rsp = s.regs.rsp := by
  cases dst with
  | reg reg high =>
    cases reg <;> first | contradiction | (apply setReg_rsp_other; decide)
  | mem ea => rfl
  | imm v => cases fact : s.ms <;> simp [Cpu.writeOperand, Cpu.halt, fact]

private theorem halt_rsp (s : Cpu) (fault : MsErr) : (s.halt fault).regs.rsp = s.regs.rsp := by cases fact : s.ms <;> simp [Cpu.halt, fact]

private theorem rip_rsp (s : Cpu) (p : Val) : (s.setRip p).regs.rsp = s.regs.rsp := rfl

private theorem checked_rsp (s : Cpu) (p : Val) : (s.setRipChecked p).regs.rsp = s.regs.rsp := by
  simp only [Cpu.setRipChecked, rsp_ite, halt_rsp]
  simp

private theorem flags_rsp (s : Cpu) (f : Flags) : (s.setFlags f).regs.rsp = s.regs.rsp := rfl

private theorem undef_rsp (s : Cpu) : s.undefBit.2.regs.rsp = s.regs.rsp := rfl


def neutralOrdinaryStack : Op → Bool
  | .bin .cmp .. | .bin .test .. => true
  | .bin _ _ dst _ | .un _ _ dst | .mov _ dst _ | .shift _ _ dst _ | .setcc _ dst =>
    !writesStackRegister dst
  | .lea _ r _ | .movx _ _ _ r _ | .imulr _ r _ _ | .cmov _ _ r _ | .bswap _ r => decide (r ≠ .rsp)
  | .jmp (.rel _) | .jcc .. => true
  | _ => false

set_option maxHeartbeats 300000 in
theorem ordinary_stack_neutral (s : Cpu) (i : Instr) (live : s.ms = none)
    (neutral : neutralOrdinaryStack i.op = true) : (step i s).regs.rsp = s.regs.rsp := by
  cases i with
  | mk op len =>
    cases op <;> simp only [neutralOrdinaryStack, Bool.false_eq_true] at neutral
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹BinKind›
    all_goals try simp only [neutralOrdinaryStack, Bool.false_eq_true, Bool.not_eq_true,
      decide_eq_true_eq] at neutral
    all_goals try cases ‹UnKind›
    all_goals simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
      rsp_ite, halt_rsp, rip_rsp, checked_rsp, flags_rsp, undef_rsp, writeOperand_rsp_other, setReg_rsp_other,
      neutral, ite_self]
    all_goals try simp (discharger := assumption) only [writeOperand_rsp_other, setReg_rsp_other, ite_self, flags_rsp, undef_rsp, rsp_ite, halt_rsp]
    all_goals cases ‹Size› <;>
      simp (discharger := assumption) only [rip_rsp, setReg_rsp_other, rsp_ite, halt_rsp, ite_self]

def neutralStack (i : Instr) : Bool :=
  neutralOrdinaryStack i.op || decide (i = Discv5.Copy.X86_64.copyBytes) ||
    decide (i = Discv5.Zero.X86_64.zeroBytes) || decide (i = ⟨.bitcnt .bsr .q .rdx (.reg .rdx), 4⟩)

theorem neutral_stack_effect (s : Cpu) (i : Instr) (live : s.ms = none)
    (clear : s.flags.df = false) (quiet : neutralStack i = true) : (step i s).regs.rsp = s.regs.rsp := by
  simp only [neutralStack, Bool.or_eq_true, decide_eq_true_eq] at quiet
  rcases quiet with (((ordinary | copy) | zero) | scan)
  · exact ordinary_stack_neutral s i live ordinary
  · subst i
    by_cases length : s.regs.rcx = 0#64
    · rw [Discv5.Copy.X86_64.iterationExit _ live length]
    · rw [Discv5.Copy.X86_64.iteration _ live clear length]
  · subst i
    by_cases length : s.regs.rcx = 0#64
    · rw [Discv5.Zero.X86_64.iterationExit _ live length]
    · have appliesStore : repApplies .rep .stos = true := by decide
      simp [Discv5.Zero.X86_64.zeroBytes, step, Cpu.stopped, live, Op.lockIllegal,
        appliesStore, RepPrefix.terminates, Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
        stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes, Mem.writeSize, Mem.writeN, clear, length]
  · subst i
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, bitScanStep]
    repeat' first | rfl | split

end Discv5.NodeAdd.X86_64
