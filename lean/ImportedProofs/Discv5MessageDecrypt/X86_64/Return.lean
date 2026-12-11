import ImportedProofs.Discv5MessageDecrypt.X86_64.Setup

namespace Discv5.MessageDecrypt.X86_64

open X86

def rejected : Instr := ⟨.mov .d (.reg .rax) (.imm 7), 5⟩

def compareStatus : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩

def acceptedBranch : Instr := ⟨.jcc .ne 5, 2⟩

def release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 1320), 7⟩

def restoreReg (reg : GPR) (len : Nat) : Instr := ⟨.pop .q (.reg reg), len⟩

def restore : List Instr :=
  [release, restoreReg .r15 2, restoreReg .r14 2, restoreReg .r13 2, restoreReg .r12 2,
   restoreReg .rbp 1, restoreReg .rbx 1]

def returnInst : Instr := ⟨.ret, 1⟩

set_option cbv.warning false in
theorem decoded_returns :
    (offsets.drop 34).map (decode archive) =
      ([compareStatus, acceptedBranch, rejected] ++ restore ++ [returnInst]).map some := by cbv

def redirectStatus (s : Cpu) : Cpu :=
  let tested := step compareStatus s
  let branch := step acceptedBranch tested
  if Cc.ne.eval tested.flags then branch else step rejected branch

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_rejected (s : Cpu) (live : s.ms = none) :
    step rejected s = {s with regs := s.regs.set .rax 7#64, rip := s.rip + 5#64} := by
  simp [rejected, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]
  rfl

theorem test_status (x : Val) (flags : Flags) :
    Cc.ne.eval (Flags.sub .q x 3#64 flags) = decide (x ≠ 3#64) := by
  have zero : (x - 3#64 = 0#64) ↔ x = 3#64 := by
    constructor
    · intro eq
      calc
        x = x - 3#64 + 3#64 := (BitVec.sub_add_cancel _ _).symm
        _ = 3#64 := by rw [eq, BitVec.zero_add]
    · intro eq
      simp [eq]
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
  by_cases eq : x = 3#64 <;> simp [eq, zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem redirected_result (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 11#64) = true) :
    (redirectStatus s).rip = s.rip + 11#64 ∧ (redirectStatus s).ms = none ∧
    (redirectStatus s).mem = s.mem ∧ (redirectStatus s).regs.get .rsp = s.regs.get .rsp ∧
    (redirectStatus s).regs.get .rax = if s.regs.get .rax = 3#64 then 7#64 else s.regs.get .rax := by
  unfold redirectStatus
  rw [compareStatus, step_cmp_reg_imm _ _ _ live]
  simp only [Cpu.getReg, Value.trunc_q, Bool.false_eq_true, if_false]
  have statusTest : Cc.ne.eval (Flags.sub .q (s.regs.get .rax) (3 : Val) s.flags) =
      decide (s.regs.get .rax ≠ 3#64) := test_status _ _
  rw [acceptedBranch, step_jcc]
  · simp only [statusTest]
    by_cases bad : s.regs.get .rax = 3#64
    · simp only [bad, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true]
      rw [step_rejected] <;> try exact live
      simp [BitVec.add_assoc, Regs.get_set_ne, live]
    · simp only [bad, ne_eq, not_false_eq_true, decide_true, if_true, if_false, BitVec.add_assoc, live, and_true]
      rfl
  · exact live
  · intro _
    change canonical (s.rip + 4#64 + 2#64 + 5#64) = true
    simpa only [BitVec.add_assoc] using target

theorem step_release (s : Cpu) (live : s.ms = none) :
    step release s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 1320#64)
      rip := s.rip + 7#64
      flags := Flags.add .q (s.regs.get .rsp) 1320#64 s.flags} := by
  simp [release, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult]

theorem step_restore (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat)
    (notSp : GPR.rsp ≠ r) :
    step (restoreReg r len) s = {s with
      regs := (s.regs.set .rsp (s.regs.get .rsp + 8#64)).set r (s.mem.readSize .q (s.regs.get .rsp))
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [restoreReg, step_pop_reg _ _ live notSp, Size.bytes, Value.writeView]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem restore_state (s : Cpu) (live : s.ms = none) :
    let out := executeLinear restore s
    let sp := s.regs.get .rsp + 1320#64
    out.rip = s.rip + 17#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rsp = s.regs.get .rsp + 1368#64 ∧ out.regs.get .rax = s.regs.get .rax ∧
    out.regs.get .r15 = s.mem.readSize .q sp ∧
    out.regs.get .r14 = s.mem.readSize .q (sp + 8#64) ∧
    out.regs.get .r13 = s.mem.readSize .q (sp + 16#64) ∧
    out.regs.get .r12 = s.mem.readSize .q (sp + 24#64) ∧
    out.regs.get .rbp = s.mem.readSize .q (sp + 32#64) ∧
    out.regs.get .rbx = s.mem.readSize .q (sp + 40#64) := by
  have not15 : GPR.rsp ≠ .r15 := by decide
  have not14 : GPR.rsp ≠ .r14 := by decide
  have not13 : GPR.rsp ≠ .r13 := by decide
  have not12 : GPR.rsp ≠ .r12 := by decide
  have notBP : GPR.rsp ≠ .rbp := by decide
  have notBX : GPR.rsp ≠ .rbx := by decide
  simp [executeLinear, restore, step_release, step_restore, not15, not14, not13, not12, notBP, notBX,
    live, Regs.get_set_ne, BitVec.add_assoc]

theorem step_return (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInst s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
      rip := s.mem.readSize .q (s.regs.get .rsp)} := by
  rw [returnInst, step_ret_taken live target]
  rfl

end Discv5.MessageDecrypt.X86_64
