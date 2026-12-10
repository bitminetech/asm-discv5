import Proofs.Discv5SessionPutX86_64TerminationRegions
import Proofs.Discv5SessionPutX86_64ReadOnly
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

inductive NoWrite : Instr → Prop where
  | plain {i} (h : ReadOnly i) : NoWrite i
  | unary (op : UnKind) (sz : Size) (reg : GPR) (n : Nat) :
      NoWrite ⟨.un op sz (.reg reg), n⟩
  | conditionalMove (cc : Cc) (sz : Size) (dst src : GPR) (n : Nat) :
      NoWrite ⟨.cmov cc sz dst (.reg src), n⟩
  | compareWord (dst : GPR) (ea : Ea) (n : Nat) :
      NoWrite ⟨.bin .cmp .q (.reg dst) (.mem ea), n⟩
  | xorOctet (dst : GPR) (ea : Ea) (n : Nat) :
      NoWrite ⟨.bin .xor .b (.reg dst) (.mem ea), n⟩
  | setCondition (cc : Cc) (dst : GPR) (n : Nat) :
      NoWrite ⟨.setcc cc (.reg dst), n⟩
  | pop (dst : GPR) (n : Nat) : NoWrite ⟨.pop .q (.reg dst), n⟩

theorem NoWrite.memEffect {s : Cpu} {i : Instr} (h : NoWrite i) :
    (step i s).mem = s.mem := by
  cases h with
  | plain h => exact h.memEffect
  | unary op sz reg n =>
    cases op <;> cases sz
    all_goals simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg,
      Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, wellFormed2,
      Operand.isMem, Operand.locked, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_and, Bool.false_or, Bool.not_false]
    all_goals repeat' first | rfl | split
  | conditionalMove cc sz dst src n =>
    cases sz
    all_goals simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg,
      Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
    all_goals repeat' first | rfl | split
  | compareWord dst ea n =>
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | xorOctet dst ea n =>
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | setCondition cc dst n =>
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.writeOperand,
      Operand.locked, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split
  | pop dst n =>
    simp only [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.popValue,
      Cpu.writeOperand, Operand.locked, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_and, Bool.false_or, Bool.not_false]
    repeat' first | rfl | split

end Discv5.SessionPut.X86_64
