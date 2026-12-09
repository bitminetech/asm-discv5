import Std.Tactic.BVDecide

import Proofs.Discv5ShellNowX86_64WindowsRun

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline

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
  unfold called
  exact ((reserved_untouched s).trans (untouched_push _ _)).trans (untouched_rip _ _)

theorem returned_untouched (api : Val) (c : Completion) (s : Cpu) : Untouched s (returned api c s) := by
  unfold returned
  exact ((called_untouched s).trans (untouched_rip _ _)).trans (completion_untouched _ _)

theorem released_untouched (api : Val) (c : Completion) (s : Cpu) : Untouched s (released api c s) := by
  unfold released
  exact (((returned_untouched api c s).trans (untouched_addflags _ _ _)).trans (untouched_rsp _ _)).trans (untouched_rip _ _)

theorem finished_untouched (api : Val) (c : Completion) (s : Cpu) : Untouched s (finished api c s) := by
  unfold finished
  exact ((released_untouched api c s).trans (untouched_rsp _ _)).trans (untouched_rip _ _)


theorem canonical_preserved {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Preserved s (finished api c s) := by
  obtain ⟨regs, vectors, df, fs, gs, mxcsr⟩ := finished_untouched api c s
  refine ⟨?_, rfl, finished_stack api c s, regs, vectors, df, fs, gs, mxcsr⟩
  change (released api c s).ms = none
  simpa [released_live] using e.live

theorem canonical_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    Frame s (finished api c s) := by
  intro a outside
  change (returned api c s).mem.read a = s.mem.read a
  exact returned_frame e c a outside

end Discv5.ShellNow.X86_64.Windows
