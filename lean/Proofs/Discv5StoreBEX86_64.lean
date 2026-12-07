import Models.Discv5StoreBEX86_64
import Proofs.Discv5StoreBE

namespace Discv5.StoreBE.X86_64

open X86

theorem initial_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.lea .q .rcx { index := some .rdx, scale := .s8 }, 8⟩ s
    after.regs = { s.regs with rcx := bitCount s.regs.rdx.toNat } ∧
    after.rip = s.rip + 8#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Ea.offset, Regs.get, Scale.toVal,
    Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  apply BitVec.eq_of_toNat_eq
  simp [bitCount, Nat.mul_comm]

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

theorem branch_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 22#64) = true) :
    let after := step ⟨.jcc .e 17, 2⟩ (step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s)
    after.rip = (if s.regs.rcx = 0#64 then s.rip + 22#64 else s.rip + 5#64) ∧
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  by_cases zero : s.regs.rcx = 0#64
  <;> simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked,
    Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
    BitVec.add_assoc, and_full, zero, target]


theorem decrement_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩ s
    after.regs = { s.regs with rcx := s.regs.rcx - 8 } ∧
    after.rip = s.rip + 4#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Flags.subResult, Value.writeView, Value.trunc, Size.mask, and_full]

theorem shift_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .q (.reg .rax) .cl, 3⟩ s
    after.regs = { s.regs with rax := s.regs.rax >>> (s.regs.rcx.toNat % 64) } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  have mask (v : Nat) : (v % 256 &&& 255) % 64 = v % 64 := by
    change (v % 2 ^ 8 &&& (2 ^ 8 - 1)) % 64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
      Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 8)]
  by_cases count : s.regs.rcx.toNat % 64 = 0
  <;> simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Regs.get,
    Value.trunc, Size.mask, and_full, Flags.shiftCount, mask, count, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]

theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩ s
    after.mem = s.mem.write s.regs.rdi (s.regs.rax.setWidth 8) ∧
    after.rip = s.rip + 2#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Mem.writeSize, Mem.writeN, Value.trunc, Size.mask, low]


theorem copy_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s
    after.regs = { s.regs with rax := s.regs.rsi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView,
    Value.trunc, Size.mask, and_full]

theorem increment_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.un .inc .q (.reg .rdi), 3⟩ s
    after.regs = { s.regs with rdi := s.regs.rdi + 1 } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Flags.addResult, Value.writeView,
    Value.trunc, Size.mask, and_full]

theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    target, Value.writeView]

end Discv5.StoreBE.X86_64
