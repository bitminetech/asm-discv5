import Proofs.Discv5ShellNowX86_64MacOSExecute

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def cleared (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ (returned api c s)
def divisor (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  step ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩ (cleared api c s)
def divided (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  step ⟨.muldiv .div .q (.reg .rcx),3⟩ (divisor api c s)

theorem quotient (value : Val) :
    Value.divPairU .q 0 value 1000000 =
      some (BitVec.ofNat 64 (value.toNat / 1000000), BitVec.ofNat 64 (value.toNat % 1000000)) := by
  have bound : ¬value.toNat / 1000000 ≥ 2^64 := by
    have h := value.isLt
    have d := Nat.div_le_self value.toNat 1000000
    omega
  simp [Value.divPairU, Value.dividendU, Value.uval, Size.bits, bound]

theorem clear_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ u
    v.ms = none ∧ v.rip = u.rip + 2 ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp ∧
    v.regs.rax = u.regs.rax ∧ v.regs.rdx = 0 := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

theorem divisor_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩ u
    v.ms = none ∧ v.rip = u.rip + 5 ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp ∧
    v.regs.rax = u.regs.rax ∧ v.regs.rdx = u.regs.rdx ∧ v.regs.rcx = 1000000 := by
  rw [step_mov_reg_imm .d .rcx 1000000 live]
  simp [Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, live]

theorem before_divide {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (cleared api c s).ms = none ∧ (cleared api c s).rip = s.rip + 17 ∧
    (cleared api c s).mem = (called api s).mem ∧ (cleared api c s).regs.rsp = s.regs.rsp - 8 ∧
    (divisor api c s).ms = none ∧ (divisor api c s).rip = s.rip + 22 ∧
    (divisor api c s).mem = (called api s).mem ∧ (divisor api c s).regs.rsp = s.regs.rsp - 8 ∧
    (divisor api c s).regs.rax = c.value ∧ (divisor api c s).regs.rdx = 0 ∧
    (divisor api c s).regs.rcx = 1000000 := by
  have live : (returned api c s).ms = none := by simpa [returned_live] using e.live
  have h := clear_info (returned api c s) live
  change (cleared api c s).ms = none ∧ (cleared api c s).rip = (returned api c s).rip + 2 ∧
    (cleared api c s).mem = (returned api c s).mem ∧ (cleared api c s).regs.rsp = (returned api c s).regs.rsp ∧
    (cleared api c s).regs.rax = (returned api c s).regs.rax ∧ (cleared api c s).regs.rdx = 0 at h
  have k := divisor_info (cleared api c s) h.1
  change (divisor api c s).ms = none ∧ (divisor api c s).rip = (cleared api c s).rip + 5 ∧
    (divisor api c s).mem = (cleared api c s).mem ∧ (divisor api c s).regs.rsp = (cleared api c s).regs.rsp ∧
    (divisor api c s).regs.rax = (cleared api c s).regs.rax ∧ (divisor api c s).regs.rdx = (cleared api c s).regs.rdx ∧
    (divisor api c s).regs.rcx = 1000000 at k
  simp only [returned_pc, returned_mem, returned_sp, returned_value] at h
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, k.1, ?_, k.2.2.1.trans h.2.2.1,
    k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1,
    k.2.2.2.2.2.1.trans h.2.2.2.2.2, k.2.2.2.2.2.2⟩
  · simpa [BitVec.add_assoc] using h.2.1
  · rw [k.2.1, h.2.1]; simp [BitVec.add_assoc]

theorem divided_values {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (divided api c s).regs.rax = c.value / 1000000 ∧ (divided api c s).ms = none := by
  have values := before_divide e c
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided, step, Cpu.stopped, values, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full]
  have q := quotient c.value
  change Value.divPairU .q 0#64 c.value 1000000#64 = _ at q
  rw [q]
  simp [values, BitVec.udiv_def]


theorem divided_info {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (divided api c s).rip = s.rip + 25 ∧ (divided api c s).mem = (called api s).mem ∧
    (divided api c s).regs.rsp = s.regs.rsp - 8 := by
  have values := before_divide e c
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided, step, Cpu.stopped, values, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full]
  have q := quotient c.value
  change Value.divPairU .q 0#64 c.value 1000000#64 = _ at q
  rw [q]
  simp [values, BitVec.add_assoc]

end Discv5.ShellNow.X86_64.MacOS
