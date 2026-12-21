import ImportedProofs.Secp256k1Sign.InitOpenX86_64
import ImportedProofs.Secp256k1Sign.RecordFinalX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.X86_64 (key_test success_step)

set_option maxRecDepth 34000
set_option maxHeartbeats 4000000

def checkStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩

theorem key_check (s : Cpu) (base : Val) (live : s.ms = none) (pc : s.rip = base + 53)
    (small : s.regs.rax.toNat ≤ 23) (target : canonical (base + 67) = true) :
    let t := execute keyTest s
    t.rip = base + (if s.regs.rax = 0 then 67 else 57) ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let q := step RecordBuild.X86_64.keyTest s
  obtain ⟨ip,regs,live',mem,df,cond⟩ := key_test live small
  have dst : q.rip + BitVec.ofNat 64 2 + 10 = base + 67 := by
    rw [show q.rip = _ from ip,pc]
    simp [BitVec.add_assoc]
  have z : Cc.e.eval q.flags = decide (s.regs.rax = 0) := by
    have neg : Cc.ne.eval q.flags = decide (s.regs.rax ≠ 0) := cond
    change (!q.flags.zf) = _ at neg
    have h := congrArg Bool.not neg
    simpa [Cc.eval] using h
  dsimp only
  rw [show execute keyTest s = step ⟨.jcc .e 10,2⟩ q from rfl]
  rw [step_jcc .e _ live' (fun _ => dst.symm ▸ target),z]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_true good,if_true]
    exact ⟨dst,live',regs,mem,df⟩
  · simp only [if_neg good,decide_eq_false good,Bool.false_eq_true,if_false]
    refine ⟨?_,live',regs,mem,df⟩
    change q.rip + 2 = _
    rw [show q.rip = _ from ip,pc]
    simp [BitVec.add_assoc]

theorem status_check (s : Cpu) (base : Val)
    (live : s.ms = none) (pc : s.rip = base + 317)
    (target : canonical (base + 353) = true) :
    let t := execute status s
    t.rip = base + (if s.regs.rax = 0 then 322
        else 353) ∧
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
  have dst : q.rip + BitVec.ofNat 64 2 + 31 =
      base + 353 := by
    rw [ip,pc]; simp [BitVec.add_assoc]
  dsimp only
  rw [show execute status s = step ⟨.jcc .ne 31,2⟩ q from rfl]
  rw [step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 2 = _
    rw [ip,pc]; simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

theorem reject (s : Cpu) (base : Val) (live : s.ms = none) (pc : s.rip = base + 57)
    (target : canonical (base + 353) = true) :
    let t := execute rejection s
    t.rip = base + 353 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem ∧ t.ms = none ∧ t.regs.rax = 2 := by
  simp only [execute,rejection,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rax 2 live]
  have dst : s.rip + 5#64 + 5#64 + 286 = base + 353 := by rw [pc]; simp [BitVec.add_assoc]
  rw [step_jmp_rel 286 (by exact live) (by exact dst.symm ▸ target)]
  exact ⟨dst,rfl,rfl,live,rfl⟩

theorem success (s : Cpu) (live : s.ms = none) :
    let t := execute ok s
    t.rip = s.rip + 2 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem ∧ t.ms = none ∧ t.regs.rax = 0 :=
  success_step live

end Discv5.Init.X86_64
