import ImportedProofs.Discv5ChallengeNew.X86_64.Setup

namespace Discv5.ChallengeNew.X86_64

open X86

def release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩

def restoreReg (reg : GPR) (len : Nat) : Instr := ⟨.pop .q (.reg reg), len⟩

def restore : List Instr :=
  [release, restoreReg .r15 2, restoreReg .r14 2, restoreReg .r13 2, restoreReg .r12 2,
   restoreReg .rbp 1, restoreReg .rbx 1]

def returnInst : Instr := ⟨.ret, 1⟩

theorem restore_decodes :
    [209, 213, 215, 217, 219, 221, 222, 223].map fetchAt =
      (restore ++ [returnInst]).map some := by decide +kernel

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_release (s : Cpu) (live : s.ms = none) :
    step release s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
      rip := s.rip + 4#64
      flags := Flags.add .q (s.regs.get .rsp) 8#64 s.flags} := by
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
    let sp := s.regs.get .rsp + 8#64
    out.rip = s.rip + 14#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rsp = s.regs.get .rsp + 56#64 ∧ out.regs.get .rax = s.regs.get .rax ∧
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

end Discv5.ChallengeNew.X86_64
