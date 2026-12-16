import Proofs.Discv5PacketEncodeX86_64Branch

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def flagSite (flag : Val) : Site :=
  if flag = 0#64 then 25 else if flag = 1#64 then 25 else if flag ≠ 2#64 then 146 else 21

def challengeLength (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 24#64}, rip := s.rip + 5#64}

def flagState (base : Val) (s : Cpu) :=
  let a := selected s (s.regs.r15) 0 (sitePC base 16)
  let b := challengeLength a
  let c := selected b (s.regs.r15) 1 (sitePC base 19)
  if s.regs.r15 = 0#64 then selected s (s.regs.r15) 0 (sitePC base 25)
  else if s.regs.r15 = 1#64 then selected b (s.regs.r15) 1 (sitePC base 25)
  else selected c (s.regs.r15) 2 (sitePC base (if s.regs.r15 ≠ 2#64 then 146 else 21))

def flagTrace (base : Val) (s : Cpu) :=
  let a := selected s (s.regs.r15) 0 (sitePC base 16)
  let b := challengeLength a
  let c := selected b (s.regs.r15) 1 (sitePC base 19)
  let first := compareTrace s .r15 0 .e 48 4 2
  let second := [(a,⟨.mov .d (.reg .rcx) (.imm 24),5⟩)] ++ compareTrace b .r15 1 .e 37 4 2
  if s.regs.r15 = 0#64 then first else if s.regs.r15 = 1#64 then first ++ second
  else first ++ (second ++ compareTrace c .r15 2 .ne 654 4 6)

theorem flag_path (rel : Relocations base p calls) (start : Cursor base calls 14 s)
    (canon : ∀ i, canonical (sitePC base i) = true) :
    Path base s (flagTrace base s) (flagState base s) ∧
    Cursor base calls (flagSite (s.regs.r15)) (flagState base s) := by
  let a := selected s (s.regs.r15) 0 (sitePC base 16)
  let b := challengeLength a
  let c := selected b (s.regs.r15) 1 (sitePC base 19)
  unfold flagTrace flagState flagSite
  dsimp only
  by_cases ordinary : s.regs.r15 = 0#64
  · simp only [if_pos ordinary]
    exact compare_branch rel start 15 25 .r15 0 .e 48 4 2 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true ordinary) rfl rfl (canon _)
  simp only [if_neg ordinary]
  have first := compare_branch rel start 15 16 .r15 0 .e 48 4 2 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false ordinary) rfl rfl (canon _)
  have ca : Cursor base calls 16 a := first.2
  have cb : Cursor base calls 17 b := by
    refine ⟨ca.live,?_,ca.image⟩
    change a.rip + 5#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]
    rfl
  have li : Path base a [(a,⟨.mov .d (.reg .rcx) (.imm 24),5⟩)] b := by
    have eff : step ⟨.mov .d (.reg .rcx) (.imm 24),5⟩ a = b := by
      rw [step_mov_reg_imm .d .rcx 24 ca.live]
      rfl
    exact ca.more rel rfl eff (.done _)
  by_cases challenge : s.regs.r15 = 1#64
  · simp only [if_pos challenge]
    have second := compare_branch rel cb 18 25 .r15 1 .e 37 4 2 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true challenge) rfl rfl (canon _)
    exact ⟨first.1.append (li.append second.1),second.2⟩
  simp only [if_neg challenge]
  have second := compare_branch rel cb 18 19 .r15 1 .e 37 4 2 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false challenge) rfl rfl (canon _)
  have cc : Cursor base calls 19 c := second.2
  by_cases bad : s.regs.r15 ≠ 2#64
  · simp only [if_pos bad]
    have last := compare_branch rel cc 20 146 .r15 2 .ne 654 4 6 true rfl rfl
      (by rw [is_different]; exact decide_eq_true bad) rfl rfl (canon _)
    exact ⟨first.1.append ((li.append second.1).append last.1),last.2⟩
  · simp only [if_neg bad]
    have last := compare_branch rel cc 20 21 .r15 2 .ne 654 4 6 false rfl rfl
      (by rw [is_different]; exact decide_eq_false bad) rfl rfl (canon _)
    exact ⟨first.1.append ((li.append second.1).append last.1),last.2⟩

theorem flag_result (base : Val) (s : Cpu) :
    let t := flagState base s
    t.regs.r15 = s.regs.r15 ∧
    t.regs.rcx = (if s.regs.r15 = 0#64 then s.regs.rcx else 24#64) ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  dsimp only [flagState]
  by_cases h : s.regs.r15 = 0#64
  · simp only [if_pos h]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · simp only [if_neg h]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
