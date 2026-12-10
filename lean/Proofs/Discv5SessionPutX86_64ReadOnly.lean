import Models.Discv5SessionPutX86_64
import X86.Theorems
namespace Discv5.SessionPut.X86_64
open X86

inductive ReadOnly : Instr → Prop where
  | address (reg : GPR) (ea : Ea) (n : Nat) : ReadOnly ⟨.lea .q reg ea, n⟩
  | immediate (sz : Size) (reg : GPR) (value : Val) (n : Nat) :
      ReadOnly ⟨.mov sz (.reg reg) (.imm value), n⟩
  | move (sz : Size) (dst src : GPR) (n : Nat) : ReadOnly ⟨.mov sz (.reg dst) (.reg src), n⟩
  | word (reg : GPR) (ea : Ea) (n : Nat) : ReadOnly ⟨.mov .q (.reg reg) (.mem ea), n⟩
  | octet (reg : GPR) (ea : Ea) (n : Nat) : ReadOnly ⟨.movx .zero .d .b reg (.mem ea), n⟩
  | compare (ea : Ea) (value : Val) (n : Nat) : ReadOnly ⟨.bin .cmp .q (.mem ea) (.imm value), n⟩
  | binaryReg (op : BinKind) (sz : Size) (dst src : GPR) (n : Nat) :
      ReadOnly ⟨.bin op sz (.reg dst) (.reg src), n⟩
  | binaryImm (op : BinKind) (sz : Size) (reg : GPR) (value : Val) (n : Nat) :
      ReadOnly ⟨.bin op sz (.reg reg) (.imm value), n⟩
  | shift (reg : GPR) (value : BitVec 8) (n : Nat) :
      ReadOnly ⟨.shift .shl .q (.reg reg) (.imm8 value), n⟩
  | conditional (cc : Cc) (delta : Val) (n : Nat) : ReadOnly ⟨.jcc cc delta, n⟩
  | jump (delta : Val) (n : Nat) : ReadOnly ⟨.jmp (.rel delta), n⟩
  | ret (n : Nat) : ReadOnly ⟨.ret, n⟩


set_option linter.unusedSimpArgs false in
theorem ReadOnly.memEffect {i : Instr} {s : Cpu} (ordinary : ReadOnly i) :
    (step i s).mem = s.mem := by
  cases ordinary
  all_goals
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
    split <;> try rfl
    repeat' first | rfl | split


end Discv5.SessionPut.X86_64
