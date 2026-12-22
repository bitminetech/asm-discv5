import ImportedProofs.Secp256k1Sign.WhoBlocksX86_64
import ImportedProofs.Secp256k1Sign.RecordFinalX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.X86_64 (key_test success_step)

set_option maxRecDepth 55000
set_option maxHeartbeats 3400000

def checkStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩

theorem found_check (l : LinkLayout) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 29) (target : canonical (base + 593) = true) :
    let t := execute (block l (.test .found)) s
    t.rip = base + (if s.regs.rax = 0 then 593 else 38) ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let q := step checkStatus s
  have test : q.rip = s.rip + 3 ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.mem = s.mem ∧ q.flags.df = s.flags.df ∧ Cc.ne.eval q.flags = decide (s.regs.rax ≠ 0) := by
    unfold q
    rw [checkStatus,step_test_reg_reg .q .rax .rax live,BitVec.and_self]
    refine ⟨rfl,live,rfl,rfl,rfl,?_⟩
    change (!(Value.trunc .q (Value.trunc .q (Value.trunc .q s.regs.rax)) == 0#64)) = _
    simp [Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp
  obtain ⟨ip,ok,regs,mem,df,cond⟩ := test
  have z : Cc.e.eval q.flags = decide (s.regs.rax = 0) := by
    change (!q.flags.zf) = _ at cond
    simpa [Cc.eval] using congrArg Bool.not cond
  have dst : q.rip + BitVec.ofNat 64 6 + 555 = base + 593 := by
    rw [ip,pc]
    simp [BitVec.add_assoc]
  dsimp only
  rw [show execute (block l (.test .found)) s = step ⟨.jcc .e 555,6⟩ q from rfl]
  rw [step_jcc .e _ ok (fun _ => dst.symm ▸ target),z]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩
  · simp only [if_neg good,decide_eq_false good,Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 6 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]

theorem key_check (l : LinkLayout) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 101) (target : canonical (base + 593) = true) :
    let t := execute (block l (.test .key)) s
    t.rip = base + (if s.regs.rax = 0 then 110 else 593) ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let q := step checkStatus s
  have test : q.rip = s.rip + 3 ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.mem = s.mem ∧ q.flags.df = s.flags.df ∧ Cc.ne.eval q.flags = decide (s.regs.rax ≠ 0) := by
    unfold q
    rw [checkStatus,step_test_reg_reg .q .rax .rax live,BitVec.and_self]
    refine ⟨rfl,live,rfl,rfl,rfl,?_⟩
    change (!(Value.trunc .q (Value.trunc .q (Value.trunc .q s.regs.rax)) == 0#64)) = _
    simp [Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp
  obtain ⟨ip,ok,regs,mem,df,cond⟩ := test
  have dst : q.rip + BitVec.ofNat 64 6 + 483 = base + 593 := by
    rw [ip,pc]
    simp [BitVec.add_assoc]
  dsimp only
  rw [show execute (block l (.test .key)) s = step ⟨.jcc .ne 483,6⟩ q from rfl]
  rw [step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 6 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

theorem derived_check (l : LinkLayout) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 180) (target : canonical (base + 593) = true) :
    let t := execute (block l (.test .derived)) s
    t.rip = base + (if s.regs.rax = 0 then 189 else 593) ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let q := step checkStatus s
  have test : q.rip = s.rip + 3 ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.mem = s.mem ∧ q.flags.df = s.flags.df ∧ Cc.ne.eval q.flags = decide (s.regs.rax ≠ 0) := by
    unfold q
    rw [checkStatus,step_test_reg_reg .q .rax .rax live,BitVec.and_self]
    refine ⟨rfl,live,rfl,rfl,rfl,?_⟩
    change (!(Value.trunc .q (Value.trunc .q (Value.trunc .q s.regs.rax)) == 0#64)) = _
    simp [Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp
  obtain ⟨ip,ok,regs,mem,df,cond⟩ := test
  have dst : q.rip + BitVec.ofNat 64 6 + 404 = base + 593 := by
    rw [ip,pc]
    simp [BitVec.add_assoc]
  dsimp only
  rw [show execute (block l (.test .derived)) s = step ⟨.jcc .ne 404,6⟩ q from rfl]
  rw [step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 6 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

theorem signed_check (l : LinkLayout) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 222) (target : canonical (base + 593) = true) :
    let t := execute (block l (.test .signed)) s
    t.rip = base + (if s.regs.rax = 0 then 231 else 593) ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let q := step checkStatus s
  have test : q.rip = s.rip + 3 ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.mem = s.mem ∧ q.flags.df = s.flags.df ∧ Cc.ne.eval q.flags = decide (s.regs.rax ≠ 0) := by
    unfold q
    rw [checkStatus,step_test_reg_reg .q .rax .rax live,BitVec.and_self]
    refine ⟨rfl,live,rfl,rfl,rfl,?_⟩
    change (!(Value.trunc .q (Value.trunc .q (Value.trunc .q s.regs.rax)) == 0#64)) = _
    simp [Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp
  obtain ⟨ip,ok,regs,mem,df,cond⟩ := test
  have dst : q.rip + BitVec.ofNat 64 6 + 362 = base + 593 := by
    rw [ip,pc]
    simp [BitVec.add_assoc]
  dsimp only
  rw [show execute (block l (.test .signed)) s = step ⟨.jcc .ne 362,6⟩ q from rfl]
  rw [step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 6 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

theorem encoded_check (l : LinkLayout) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 525) (target : canonical (base + 593) = true) :
    let t := execute (block l (.test .encoded)) s
    t.rip = base + (if s.regs.rax = 0 then 530 else 593) ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let q := step checkStatus s
  have test : q.rip = s.rip + 3 ∧ q.ms = none ∧ q.regs = s.regs ∧
      q.mem = s.mem ∧ q.flags.df = s.flags.df ∧ Cc.ne.eval q.flags = decide (s.regs.rax ≠ 0) := by
    unfold q
    rw [checkStatus,step_test_reg_reg .q .rax .rax live,BitVec.and_self]
    refine ⟨rfl,live,rfl,rfl,rfl,?_⟩
    change (!(Value.trunc .q (Value.trunc .q (Value.trunc .q s.regs.rax)) == 0#64)) = _
    simp [Value.trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp
  obtain ⟨ip,ok,regs,mem,df,cond⟩ := test
  have dst : q.rip + BitVec.ofNat 64 2 + 63 = base + 593 := by
    rw [ip,pc]
    simp [BitVec.add_assoc]
  dsimp only
  rw [show execute (block l (.test .encoded)) s = step ⟨.jcc .ne 63,2⟩ q from rfl]
  rw [step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 2 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

end Discv5.OnWhoareyou.X86_64
