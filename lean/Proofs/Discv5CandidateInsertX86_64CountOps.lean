import Proofs.Discv5CandidateInsertX86_64TableWrite

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

private theorem and_full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
private theorem imulr_q : imulrEncodable .q = true := by decide
local macro "simp_compute" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, Flags.sub,
    Flags.subCF, Value.uval, and_full, ambient, Discv5.CandidateFind.X86_64.ambient,
    Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem, imulr_q, Flags.mulFlags, Value.isZero])

theorem loadCount (s : Cpu) (live : s.ms = none) :
    Effect s (retire 56 s) {s.regs with rax := s.mem.readSize .q (s.regs.rbx + 48)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rax) (.mem (relative .rbx 48)), 4⟩ s) _ _
  rw [step_mov_reg_mem .q .rax (relative .rbx 48) live rfl]
  constructor <;> simp [Cpu.setReg, Cpu.setRip, Cpu.getReg, Cpu.readMem, Regs.set, Regs.get, Value.writeView_q, Ea.addr, Ea.offset, relative, ambient, Discv5.CandidateFind.X86_64.ambient] <;> rfl

theorem incrementCount (s : Cpu) (live : s.ms = none) :
    Effect s (retire 57 s) {s.regs with rax := s.regs.rax + 1} (s.rip + 3) := by
  change Effect s (step ⟨.un .inc .q (.reg .rax), 3⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem compareCount (s : Cpu) (live : s.ms = none) :
    Effect s (retire 59 s) s.regs (s.rip + 3) ∧
      (retire 59 s).flags.cf = s.regs.rax.ult s.regs.rcx ∧
      (retire 59 s).flags.zf = (s.regs.rax == s.regs.rcx) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ s).flags.cf = _ ∧
    (step ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ s).flags.zf = _
  rw [step_cmp_reg_reg .q .rax .rcx live]
  constructor
  · constructor <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, ambient, Discv5.CandidateFind.X86_64.ambient] <;> rfl
  · constructor
    · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.subCF, Regs.get, Value.uval, BitVec.ult]
    · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.fromResult, Flags.subResult, Regs.get, Value.isZero]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h
        have eq := congrArg (fun v : Val => v + s.regs.rcx) h
        simpa [BitVec.sub_add_cancel] using eq
      · intro h
        rw [h, BitVec.sub_self]

theorem selectCount (s : Cpu) (live : s.ms = none) :
    Effect s (retire 60 s) {s.regs with rax := if Cc.a.eval s.flags then s.regs.rcx else s.regs.rax} (s.rip + 4) := by
  change Effect s (step ⟨.cmov .a .q .rax (.reg .rcx), 4⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

end Discv5.CandidateInsert.X86_64
