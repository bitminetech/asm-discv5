import Std.Tactic.BVDecide

import Proofs.Discv5ShellNowX86_64WindowsRun

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Untouched (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .rsp] → t.regs.get r = s.regs.get r) ∧
  (∀ r : XmmReg, r ∈ [.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15] → t.xmm.get r = s.xmm.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

theorem Untouched.trans {s t u : Cpu} (a : Untouched s t) (b : Untouched t u) : Untouched s u := by
  obtain ⟨ar, ax, ad, af, ag, ac⟩ := a
  obtain ⟨br, bx, bd, bf, bg, bc⟩ := b
  exact ⟨fun r hr => (br r hr).trans (ar r hr), fun r hr => (bx r hr).trans (ax r hr),
    bd.trans ad, bf.trans af, bg.trans ag, bc.trans ac⟩

theorem completion_untouched (c : Completion) (s : Cpu) : Untouched s (c.finish s) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro r allowed
    cases r <;> simp_all [Completion.finish, Regs.get]
  · intro r allowed
    cases r <;> simp_all [Completion.finish, Xmms.get]
  · simp only [Completion.finish]
    simp [BitVec.and_or_distrib_right, BitVec.and_assoc]


theorem untouched_rsp (s : Cpu) (v : Val) : Untouched s (s.setReg .q .rsp v) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro r allowed
    cases r <;> simp_all [Cpu.setReg, Regs.set, Regs.get, Value.writeView]
  · intro r allowed
    rfl

theorem untouched_rcx (s : Cpu) (v : Val) : Untouched s (s.setReg .q .rcx v) := by
  refine ⟨?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Cpu.setReg, Regs.set, Regs.get, Value.writeView]

theorem untouched_rax (s : Cpu) (v : Val) : Untouched s (s.setReg .q .rax v) := by
  refine ⟨?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  intro r allowed
  cases r <;> simp_all [Cpu.setReg, Regs.set, Regs.get, Value.writeView]

theorem untouched_rip (s : Cpu) (v : Val) : Untouched s (s.setRip v) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;> intros <;> rfl

theorem untouched_mem (s : Cpu) (sz : Size) (addr value : Val) : Untouched s (s.writeMem sz addr value) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;> intros <;> rfl

theorem untouched_subflags (s : Cpu) (a b : Val) : Untouched s (s.setFlags (Flags.sub .q a b s.flags)) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · intros; rfl
  · intros; rfl
  · rfl

theorem untouched_addflags (s : Cpu) (a b : Val) : Untouched s (s.setFlags (Flags.add .q a b s.flags)) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · intros; rfl
  · intros; rfl
  · rfl

theorem untouched_push (s : Cpu) (v : Val) : Untouched s (s.push .q v) := by
  unfold Cpu.push
  exact (untouched_mem s .q _ v).trans (untouched_rsp _ _)

theorem reserved_untouched (s : Cpu) : Untouched s (reserved s) := by
  unfold reserved
  exact ((untouched_subflags s _ _).trans (untouched_rsp _ _)).trans (untouched_rip _ _)

theorem called_untouched (s : Cpu) : Untouched s (called s) := by
  have args : Untouched s (arguments s) := by
    unfold arguments
    exact ((reserved_untouched s).trans (untouched_rcx _ _)).trans (untouched_rip _ _)
  unfold called
  exact (args.trans (untouched_push _ _)).trans (untouched_rip _ _)

theorem returned_untouched (api : Val) (c : Completion) (s : Cpu) : Untouched s (returned api c s) := by
  unfold returned
  exact ((called_untouched s).trans (untouched_rip _ _)).trans (completion_untouched _ _)

private theorem clear_untouched (u : Cpu) (live : u.ms = none) :
    Untouched u (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro r allowed; try cases r
  all_goals simp_all [step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc,
    Flags.logic, Flags.fromResult]

private theorem divisor_untouched (u : Cpu) (live : u.ms = none) :
    Untouched u (step ⟨.mov .d (.reg .rcx) (.imm 10000),5⟩ u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro r allowed; try cases r
  all_goals simp_all [step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

private theorem divide_untouched (u : Cpu) (live : u.ms = none) (high : u.regs.rdx = 0)
    (divisor : u.regs.rcx = 10000) :
    Untouched u (step ⟨.muldiv .div .q (.reg .rcx),3⟩ u) := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have q := quotient u.regs.rax
  change Value.divPairU .q 0#64 u.regs.rax 10000#64 = _ at q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro r allowed; try cases r
  all_goals simp_all [step, Cpu.stopped, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full, Flags.divFlags, Flags.allSixUndef]

theorem divided_untouched {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Untouched s (divided api c s) := by
  have loadedStable : Untouched s (loaded api c s) := by
    unfold loaded
    exact ((returned_untouched api c s).trans (untouched_rax _ _)).trans (untouched_rip _ _)
  have values := before_divide e c
  have clearStable := clear_untouched (loaded api c s) (by simpa [loaded_live] using e.live)
  have divisorStable := divisor_untouched (cleared api c s) values.1
  have divideStable := divide_untouched (divisor api c s) values.2.2.2.2.1
    values.2.2.2.2.2.2.2.2.2.1 values.2.2.2.2.2.2.2.2.2.2
  exact ((loadedStable.trans clearStable).trans divisorStable).trans divideStable

theorem released_untouched {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Untouched s (released api c s) := by
  unfold released
  exact (((divided_untouched e c).trans (untouched_addflags _ _ _)).trans (untouched_rsp _ _)).trans (untouched_rip _ _)

theorem finished_untouched {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Untouched s (finished api c s) := by
  unfold finished
  exact ((released_untouched e c).trans (untouched_rsp _ _)).trans (untouched_rip _ _)

theorem canonical_preserved {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Preserved s (finished api c s) := by
  obtain ⟨regs, vectors, df, fs, gs, mxcsr⟩ := finished_untouched e c
  refine ⟨?_, rfl, finished_stack api c s, regs, vectors, df, fs, gs, mxcsr⟩
  change (released api c s).ms = none
  exact released_live e c

theorem canonical_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Frame s (finished api c s) := by
  intro a outside
  change (divided api c s).mem.read a = s.mem.read a
  rw [(divided_info e c).2.1]
  exact returned_frame e c a outside

end Discv5.ShellNow.X86_64.Windows
