import Proofs.Discv5ShellNowX86_64MacOSPublic

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Untouched (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax,.rcx,.rdx,.rsi,.rdi,.r8,.r9,.r10,.r11,.rsp] → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

theorem Untouched.trans {s t u : Cpu} (a : Untouched s t) (b : Untouched t u) : Untouched s u := by
  obtain ⟨ar, ad, af, ag, ac⟩ := a
  obtain ⟨br, bd, bf, bg, bc⟩ := b
  exact ⟨fun r hr => (br r hr).trans (ar r hr), bd.trans ad, bf.trans af, bg.trans ag, bc.trans ac⟩

theorem completion_untouched (c : Completion) (s : Cpu) : Untouched s (c.finish s) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro r allowed
    cases r <;> simp_all [Completion.finish, Regs.get]
  · simp [Completion.finish, BitVec.and_or_distrib_right, BitVec.and_assoc]

theorem untouched_rsp (s : Cpu) (v : Val) : Untouched s (s.setReg .q .rsp v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Cpu.setReg, Regs.set, Regs.get, Value.writeView]

theorem untouched_rdi (s : Cpu) (v : Val) : Untouched s (s.setReg .d .rdi v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Cpu.setReg, Regs.set, Regs.get, Value.writeView]

theorem untouched_rip (s : Cpu) (v : Val) : Untouched s (s.setRip v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intros; rfl

theorem untouched_mem (s : Cpu) (sz : Size) (addr value : Val) : Untouched s (s.writeMem sz addr value) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intros; rfl

theorem untouched_subflags (s : Cpu) (a b : Val) : Untouched s (s.setFlags (Flags.sub .q a b s.flags)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intros; rfl

theorem untouched_addflags (s : Cpu) (a b : Val) : Untouched s (s.setFlags (Flags.add .q a b s.flags)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intros; rfl

theorem untouched_push (s : Cpu) (v : Val) : Untouched s (s.push .q v) := by
  unfold Cpu.push
  exact (untouched_mem s .q _ v).trans (untouched_rsp _ _)

theorem reserved_untouched (s : Cpu) : Untouched s (reserved s) := by
  unfold reserved
  exact ((untouched_subflags s _ _).trans (untouched_rsp _ _)).trans (untouched_rip _ _)

theorem arguments_untouched (s : Cpu) : Untouched s (arguments s) := by
  unfold arguments
  exact ((reserved_untouched s).trans (untouched_rdi _ _)).trans (untouched_rip _ _)

theorem called_untouched (api : Val) (s : Cpu) : Untouched s (called api s) := by
  unfold called
  exact ((arguments_untouched s).trans (untouched_push _ _)).trans (untouched_rip _ _)

theorem returned_untouched (api : Val) (c : Completion) (s : Cpu) : Untouched s (returned api c s) := by
  unfold returned
  exact (called_untouched api s).trans (completion_untouched _ _)

theorem clear_untouched (u : Cpu) (live : u.ms = none) :
    Untouched u (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc,
    Flags.logic, Flags.fromResult]
  intro r allowed
  cases r <;> simp_all [Regs.get, Regs.set]

theorem divisor_untouched (u : Cpu) (live : u.ms = none) :
    Untouched u (step ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩ u) := by
  rw [step_mov_reg_imm .d .rcx 1000000 live]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView]

theorem division_untouched {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Untouched (divisor api c s) (divided api c s) := by
  have values := before_divide e c
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  unfold Untouched divided
  simp [step, Cpu.stopped, values, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full, Flags.divFlags, Flags.allSixUndef]
  have q := quotient c.value
  change Value.divPairU .q 0#64 c.value 1000000#64 = _ at q
  rw [q]
  simp [values, Flags.divFlags, Flags.allSixUndef]
  intro r allowed
  cases r <;> simp_all [Regs.set, Regs.get]

theorem finished_untouched {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Untouched s (finished api c s) := by
  have live : (returned api c s).ms = none := by simpa [returned_live] using e.live
  have a : Untouched s (cleared api c s) := (returned_untouched api c s).trans (clear_untouched _ live)
  have b : Untouched s (divisor api c s) := a.trans (divisor_untouched _ (before_divide e c).1)
  have d : Untouched s (divided api c s) := b.trans (division_untouched e c)
  unfold finished released
  exact ((((d.trans (untouched_addflags _ _ _)).trans (untouched_rsp _ _)).trans (untouched_rip _ _)).trans (untouched_rsp _ _)).trans (untouched_rip _ _)

theorem canonical_preserved {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Preserved s (finished api c s) := by
  obtain ⟨regs, df, fs, gs, mxcsr⟩ := finished_untouched e c
  refine ⟨?_, rfl, finished_stack api c s, regs, df, fs, gs, mxcsr⟩
  exact released_live e c

end Discv5.ShellNow.X86_64.MacOS
