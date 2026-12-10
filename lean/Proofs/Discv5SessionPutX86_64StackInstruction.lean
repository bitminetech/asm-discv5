import Proofs.Discv5SessionPutX86_64ContractParts
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def stackChanging (i : Instr) : Bool :=
  match i.op with
  | .push .q _ | .pop .q _ | .call (.rel _) | .ret => true
  | .bin .sub .q (.reg .rsp) (.imm _) | .bin .add .q (.reg .rsp) (.imm _) => true
  | _ => false

private theorem regs_set_rsp (regs : Regs) (r : GPR) (n : Val) (other : r ≠ .rsp) :
    (regs.set r n).rsp = regs.rsp := by
  cases r <;> first | rfl | contradiction

private theorem flags_register_pc_rsp (s : Cpu) (r : GPR) (n pc : Val) (flags : Flags) (other : r ≠ .rsp) :
    (((s.setFlags flags).setReg .q r n).setRip pc).regs.rsp = s.regs.rsp :=
  regs_set_rsp s.regs r _ other

private theorem imm_add_rsp (s : Cpu) (r : GPR) (value : Val) (len : Nat)
    (live : s.ms = none) (other : r ≠ .rsp) :
    (step ⟨.bin .add .q (.reg r) (.imm value), len⟩ s).regs.rsp = s.regs.rsp := by
  have effect := Discv5.Bucket.X86_64.immediate_add s r value len live
  exact (congrArg (fun t : Cpu => t.regs.rsp) effect).trans (flags_register_pc_rsp s r _ _ _ other)

private theorem dec_rsp (s : Cpu) (sz : Size) (r : GPR) (len : Nat)
    (live : s.ms = none) (other : r ≠ .rsp) :
    (step ⟨.un .dec sz (.reg r), len⟩ s).regs.rsp = s.regs.rsp :=
  (congrArg (fun t : Cpu => t.regs.rsp) (step_dec_reg (len := len) sz r live)).trans
    (regs_set_rsp s.regs r _ other)

private theorem xor_rsp (s : Cpu) (sz : Size) (r source : GPR) (len : Nat)
    (live : s.ms = none) (other : r ≠ .rsp) :
    (step ⟨.bin .xor sz (.reg r) (.reg source), len⟩ s).regs.rsp = s.regs.rsp :=
  (congrArg (fun t : Cpu => t.regs.rsp) (step_xor_reg_reg (len := len) sz r source live)).trans
    (regs_set_rsp s.regs r _ other)

private theorem sbb_rsp (s : Cpu) (sz : Size) (r : GPR) (n : Val) (len : Nat)
    (live : s.ms = none) (other : r ≠ .rsp) :
    (step ⟨.bin .sbb sz (.reg r) (.imm n), len⟩ s).regs.rsp = s.regs.rsp :=
  (congrArg (fun t : Cpu => t.regs.rsp)
    (step_sbb_reg_op (len := len) sz r false (.imm n) live rfl)).trans
    (regs_set_rsp s.regs r _ other)

local macro "ordinary_quiet_rsp" "(" running:term "," unchanged:term ")" : tactic =>
  `(tactic| (
    have stepLive := $running
    have stepQuiet := $unchanged
    simp only [stackChanging, Bool.true_eq_false] at stepQuiet
    all_goals simp only [step, Cpu.stopped, stepLive, Option.isSome_none,
      Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked, Cpu.setReg,
      Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.halt,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      wellFormed2, Operand.isMem, Bool.false_and, Bool.not_false, Bool.false_or,
      Regs.set, Regs.get, Value.writeView_q]
    all_goals repeat' first | rfl | split))

theorem own_quiet_stack (s : Cpu) (live : s.ms = none) {i : Instr}
    (member : i ∈ instructions) (quiet : stackChanging i = false) : (step i s).regs.rsp = s.regs.rsp := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | firstArithmetic | rfl | rfl | rfl | rfl | rfl | rfl | rfl | secondArithmetic | thirdArithmetic | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | fourthArithmetic | fifthArithmetic | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | subst firstArithmetic
      exact imm_add_rsp s .r14 0x30db0 7 live (by decide)
    | subst secondArithmetic
      exact imm_add_rsp s .r14 112 4 live (by decide)
    | subst thirdArithmetic
      exact dec_rsp s .q .rdx 3 live (by decide)
    | subst fourthArithmetic
      exact imm_add_rsp s .rax 1 4 live (by decide)
    | subst fifthArithmetic
      exact sbb_rsp s .q .rax 0 4 live (by decide)
    | ordinary_quiet_rsp (live, quiet)

theorem find_quiet_stack (s : Cpu) (live : s.ms = none) {i : Instr}
    (member : i ∈ Discv5.SessionFind.X86_64.instructions) (quiet : stackChanging i = false) : (step i s).regs.rsp = s.regs.rsp := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | firstArithmetic | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | secondArithmetic | thirdArithmetic | rfl | fourthArithmetic | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | subst firstArithmetic
      exact imm_add_rsp s .r12 0x30db0 7 live (by decide)
    | subst secondArithmetic
      exact imm_add_rsp s .r12 112 4 live (by decide)
    | subst thirdArithmetic
      exact dec_rsp s .q .r13 3 live (by decide)
    | subst fourthArithmetic
      exact xor_rsp s .d .rax .rax 2 live (by decide)
    | ordinary_quiet_rsp (live, quiet)

theorem equal_quiet_stack (s : Cpu) (live : s.ms = none) {i : Instr}
    (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) (quiet : stackChanging i = false) : (step i s).regs.rsp = s.regs.rsp := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with firstArithmetic | secondArithmetic | rfl | rfl | rfl | rfl | rfl | rfl | rfl | thirdArithmetic | rfl | rfl | rfl | rfl
  all_goals first
    | subst firstArithmetic
      exact xor_rsp s .d .rax .rax 2 live (by decide)
    | subst secondArithmetic
      exact xor_rsp s .d .r8 .r8 3 live (by decide)
    | subst thirdArithmetic
      exact dec_rsp s .q .rdx 3 live (by decide)
    | ordinary_quiet_rsp (live, quiet)

theorem copy_quiet_stack (s : Cpu) {i : Instr} (live : s.ms = none) (clear : s.flags.df = false)
    (member : i ∈ Discv5.Copy.X86_64.instructions) (quiet : stackChanging i = false) :
    (step i s).regs.rsp = s.regs.rsp := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp [Discv5.Copy.X86_64.loadCounter, step, Cpu.stopped, Cpu.setReg, Cpu.setRip, Cpu.halt,
      Cpu.writeOperand, Cpu.readOperand, wellFormed2, Operand.isMem, Regs.set, Regs.get, Value.writeView_q, live]
  · by_cases zero : s.regs.rcx = 0
    · rw [Discv5.Copy.X86_64.iterationExit _ live zero]
    · rw [Discv5.Copy.X86_64.iteration _ live clear zero]
  · simp [Discv5.Copy.X86_64.setResult, step, Cpu.stopped, Cpu.setReg, Cpu.setRip, Cpu.halt,
      Cpu.writeOperand, Cpu.readOperand, wellFormed2, Operand.isMem, Regs.set, Regs.get, Value.writeView_q, live]
  · simp [Discv5.Copy.X86_64.ret, stackChanging] at quiet

theorem classified_quiet_stack (s : Cpu) {i : Instr} (live : s.ms = none) (clear : s.flags.df = false)
    (member : Classified i) (quiet : stackChanging i = false) : (step i s).regs.rsp = s.regs.rsp := by
  rcases member with own | find | equal | copy
  · exact own_quiet_stack s live own quiet
  · exact find_quiet_stack s live find quiet
  · exact equal_quiet_stack s live equal quiet
  · exact copy_quiet_stack s live clear copy quiet

end Discv5.SessionPut.X86_64
