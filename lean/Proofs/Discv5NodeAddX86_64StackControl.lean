import Proofs.Discv5NodeAddX86_64StackInstruction
import Proofs.Discv5NodeAddX86_64StackSegment

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

/-- A neutral instruction can advance, take its relative branch, or leave
the PC at the current instruction. The last option includes REP iterations. -/
def neutralSuccessors (pc : Val) (i : Instr) : List Val :=
  let next := pc + BitVec.ofNat 64 i.len
  match i.op with
  | .jcc _ off | .jmp (.rel off) => [pc, next, next + off]
  | _ => [pc, next]

private theorem halt_pc (s : Cpu) (fault : MsErr) : (s.halt fault).rip = s.rip := by
  cases status : s.ms <;> simp [Cpu.halt, status]

private theorem write_pc (s : Cpu) (sz : Size) (nr : Val) (dst : Operand) (v : Val) :
    (s.writeOperand sz nr dst v).rip = s.rip := by
  cases dst <;> simp [Cpu.writeOperand, Cpu.setReg, Cpu.writeMem, halt_pc]

private theorem set_pc_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).rip = if p then a.rip else b.rip := by split <;> rfl

private theorem checked_pc (s : Cpu) (pc : Val) :
    (s.setRipChecked pc).rip = if canonical pc then pc else s.rip := by
  simp only [Cpu.setRipChecked, set_pc_ite, halt_pc]

private theorem ordinary_neutral_control (s : Cpu) (i : Instr) (live : s.ms = none)
    (quiet : neutralOrdinaryStack i.op = true) : (step i s).rip ∈ neutralSuccessors s.rip i := by
  cases i with
  | mk op len =>
    cases op <;> simp only [neutralOrdinaryStack, Bool.false_eq_true] at quiet
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try simp only [neutralOrdinaryStack, Bool.false_eq_true] at quiet
    all_goals simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
      neutralSuccessors, Cpu.setRip, set_pc_ite, checked_pc, halt_pc, List.mem_cons, List.not_mem_nil, or_false]
    all_goals repeat' first | (exact Or.inl rfl) | (exact Or.inr rfl) | (exact Or.inr (Or.inl rfl)) |
      (exact Or.inr (Or.inr rfl)) | split
    all_goals try cases ‹Size›
    all_goals simp [Cpu.setReg, Cpu.setRip, halt_pc]

theorem neutral_control (s : Cpu) (i : Instr) (live : s.ms = none) (clear : s.flags.df = false)
    (quiet : neutralStack i = true) : (step i s).rip ∈ neutralSuccessors s.rip i := by
  simp only [neutralStack, Bool.or_eq_true, decide_eq_true_eq] at quiet
  rcases quiet with (((ordinary | copy) | zero) | scan)
  · exact ordinary_neutral_control s i live ordinary
  · subst i
    by_cases length : s.regs.rcx = 0#64
    · rw [Discv5.Copy.X86_64.iterationExit _ live length]
      simp [neutralSuccessors, Discv5.Copy.X86_64.copyBytes, Cpu.setRip]
    · rw [Discv5.Copy.X86_64.iteration _ live clear length]
      exact List.mem_cons_self
  · subst i
    by_cases length : s.regs.rcx = 0#64
    · rw [Discv5.Zero.X86_64.iterationExit _ live length]
      simp [neutralSuccessors, Discv5.Zero.X86_64.zeroBytes, Cpu.setRip]
    · have appliesStore : repApplies .rep .stos = true := by decide
      simp [Discv5.Zero.X86_64.zeroBytes, step, Cpu.stopped, live, Op.lockIllegal,
        appliesStore, RepPrefix.terminates, Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
        stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes, Mem.writeSize, Mem.writeN,
        clear, length, neutralSuccessors]
  · subst i
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, bitScanStep,
      Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, neutralSuccessors, set_pc_ite,
      List.mem_cons, List.not_mem_nil, or_false]
    repeat' first | (exact Or.inl rfl) | (exact Or.inr rfl) | split

end Discv5.NodeAdd.X86_64
