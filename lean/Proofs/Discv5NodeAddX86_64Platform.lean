import Proofs.Discv5NodeAddX86_64Loan

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem fs_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).fsBase = if p then a.fsBase else b.fsBase := by split <;> rfl
private theorem gs_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).gsBase = if p then a.gsBase else b.gsBase := by split <;> rfl

private theorem df_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).flags.df = if p then a.flags.df else b.flags.df := by split <;> rfl
private theorem oracle_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).oracle.bits = if p then a.oracle.bits else b.oracle.bits := by split <;> rfl

private theorem xmm_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).xmm = if p then a.xmm else b.xmm := by split <;> rfl

private theorem mmx_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mmx = if p then a.mmx else b.mmx := by split <;> rfl

private theorem mxcsr_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mxcsr = if p then a.mxcsr else b.mxcsr := by split <;> rfl

private theorem shift_df (k : ShiftKind) (sz : Size) (a r : Val) (n : Nat)
    (cf ofl af : Bool) (f : Flags) : (Flags.shiftFlags k sz a r n cf ofl af f).df = f.df := rfl

theorem step_platform (s : Cpu) (i : Instr) (allowed : platformOrdinary i.op = true) :
    (step i s).fsBase = s.fsBase ∧ (step i s).gsBase = s.gsBase ∧
    (step i s).flags.df = s.flags.df ∧ (step i s).oracle.bits = s.oracle.bits ∧
    (step i s).xmm = s.xmm ∧ (step i s).mmx = s.mmx ∧ (step i s).mxcsr = s.mxcsr := by
  cases i with
  | mk op len =>
    cases op <;> simp only [platformOrdinary,Bool.false_eq_true] at allowed
    all_goals repeat first | cases ‹Operand›
    all_goals simp [step,Cpu.stopped,Cpu.halt,Cpu.setRip,Cpu.setReg,Cpu.writeMem,
      Cpu.writeMem128,Cpu.writeOperand,Cpu.readOperand,Cpu.push,Cpu.popValue,
      Cpu.setRipChecked,Cpu.undefBits,Cpu.undefBit,Cpu.setFlags,stringIter,stepVex]
    all_goals simp only [fs_ite,gs_ite,df_ite,oracle_ite,xmm_ite,mmx_ite,mxcsr_ite]
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹Size›
    all_goals simp_all [Cpu.setReg,Cpu.writeMem,Cpu.writeOperand,Cpu.halt,Cpu.setRip,
      Cpu.undefBit,Cpu.setFlags,Cpu.setRipChecked,fs_ite,gs_ite,df_ite,oracle_ite,xmm_ite,mmx_ite,mxcsr_ite,Flags.add,Flags.sub,
      Flags.logic,Flags.fromResult,shift_df,Flags.adc,Flags.sbb,Flags.inc,Flags.dec,Flags.neg,Flags.mulFlags,Oracle.draw]


end Discv5.NodeAdd.X86_64
