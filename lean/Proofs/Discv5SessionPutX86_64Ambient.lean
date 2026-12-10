import Proofs.Discv5SessionPutX86_64Determinism
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def ambientOrdinary : Op → Bool
  | .push .. | .pop .. | .bin .. | .un .. | .mov .. | .movx .. | .lea .. |
    .cmov .. | .setcc .. | .jcc .. | .jmp .. | .call .. | .ret => true
  | _ => false

def ambientAllowed (i : Instr) : Bool :=
  match i.op with
  | .repstrop .rep .movs .b => true
  | op => ambientOrdinary op


theorem own_instructions_allowed :
    instructions.all ambientAllowed = true := by decide +kernel

theorem find_instructions_allowed :
    Discv5.SessionFind.X86_64.instructions.all ambientAllowed = true := by decide +kernel

theorem equal_instructions_allowed :
    Discv5.Model.ByteEqual.X86_64.instructions.all ambientAllowed = true := by decide +kernel

theorem copy_instructions_allowed :
    Discv5.Copy.X86_64.instructions.all ambientAllowed = true := by decide +kernel

private theorem xmm_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).xmm = if p then a.xmm else b.xmm := by split <;> rfl
private theorem mmx_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mmx = if p then a.mmx else b.mmx := by split <;> rfl
private theorem mxcsr_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mxcsr = if p then a.mxcsr else b.mxcsr := by split <;> rfl
private theorem fsBase_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).fsBase = if p then a.fsBase else b.fsBase := by split <;> rfl
private theorem gsBase_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).gsBase = if p then a.gsBase else b.gsBase := by split <;> rfl
private theorem df_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).flags.df = if p then a.flags.df else b.flags.df := by split <;> rfl
private theorem oracle_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).oracle.bits = if p then a.oracle.bits else b.oracle.bits := by split <;> rfl

theorem ordinary_step_ambient (s : Cpu) (i : Instr) (allowed : ambientOrdinary i.op = true) :
    (step i s).xmm = s.xmm ∧ (step i s).mmx = s.mmx ∧ (step i s).mxcsr = s.mxcsr ∧
    (step i s).fsBase = s.fsBase ∧ (step i s).gsBase = s.gsBase ∧
    (step i s).flags.df = s.flags.df ∧ (step i s).oracle.bits = s.oracle.bits := by
  cases i with
  | mk op len =>
    cases op <;> simp only [ambientOrdinary, Bool.false_eq_true] at allowed
    all_goals repeat first | cases ‹Operand›
    all_goals simp [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
      Cpu.writeMem128, Cpu.writeOperand, Cpu.readOperand, Cpu.push, Cpu.popValue,
      Cpu.setRipChecked, Cpu.undefBits, Cpu.undefBit, Cpu.setFlags, stringIter, stepVex]
    all_goals simp only [xmm_ite, mmx_ite, mxcsr_ite, fsBase_ite, gsBase_ite, df_ite, oracle_ite]
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹JmpTarget›
    all_goals simp_all [Cpu.setReg, Cpu.writeMem, Cpu.writeOperand, Cpu.halt, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Cpu.setRipChecked, xmm_ite, mmx_ite, mxcsr_ite,
      fsBase_ite, gsBase_ite, df_ite, oracle_ite, Flags.add, Flags.sub,
      Flags.logic, Flags.fromResult, Flags.adc, Flags.sbb, Flags.inc, Flags.dec, Flags.neg, Flags.mulFlags, Oracle.draw]


theorem own_instructions_ordinary : instructions.all (fun i => ambientOrdinary i.op) = true := by decide +kernel
theorem find_instructions_ordinary :
    Discv5.SessionFind.X86_64.instructions.all (fun i => ambientOrdinary i.op) = true := by decide +kernel
theorem equal_instructions_ordinary :
    Discv5.Model.ByteEqual.X86_64.instructions.all (fun i => ambientOrdinary i.op) = true := by decide +kernel

def Ambient (s : Cpu) := (s.xmm, s.mmx, s.mxcsr, s.fsBase, s.gsBase, s.flags.df, s.oracle.bits)

theorem ordinary_ambient (s : Cpu) (i : Instr) (allowed : ambientOrdinary i.op = true) :
    Ambient (step i s) = Ambient s := by
  obtain ⟨a, b, c, d, e, f, g⟩ := ordinary_step_ambient s i allowed
  simp [Ambient, a, b, c, d, e, f, g]

theorem copy_member_ambient (s : Cpu) (i : Instr) (live : s.ms = none) (clear : s.flags.df = false)
    (member : i ∈ Discv5.Copy.X86_64.instructions) :
    Ambient (step i s) = Ambient s := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ordinary_ambient s _ (by decide)
  · by_cases zero : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit _ live zero]; rfl
    · rw [Discv5.Copy.X86_64.iteration _ live clear zero]; rfl
  · exact ordinary_ambient s _ (by decide)
  · exact ordinary_ambient s _ (by decide)

end Discv5.SessionPut.X86_64
