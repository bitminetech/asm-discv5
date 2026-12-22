import ImportedProofs.Secp256k1Sign.DatagramPacketX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def checkStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩

theorem status_check (l : LinkLayout) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 132) (target : canonical (base + 208) = true) :
    let t := execute (block l .status) s
    t.rip = base + (if s.regs.rax = 0 then 137 else 208) ∧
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
  have dst : q.rip + BitVec.ofNat 64 2 + 71 = base + 208 := by
    rw [ip,pc]
    simp [BitVec.add_assoc]
  dsimp only
  rw [show execute (block l .status) s = step ⟨.jcc .ne 71,2⟩ q from rfl]
  rw [step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 2 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

theorem afterMessage (l : LinkLayout) (s : Cpu) (base : Val)
    (live : s.ms = none) (pc : s.rip = base + 188) (target : canonical (base + 208) = true) :
    execute (block l .afterMessage) s = {s with rip := base + 208} := by
  have dst : s.rip + BitVec.ofNat 64 2 + 18 = base + 208 := by simp [pc,BitVec.add_assoc]
  change step ⟨.jmp (.rel 18),2⟩ s = _
  rw [step_jmp_rel 18 live (dst.symm ▸ target),dst]

theorem afterChallenge (l : LinkLayout) (s : Cpu) (base : Val)
    (live : s.ms = none) (pc : s.rip = base + 201) (target : canonical (base + 208) = true) :
    execute (block l .afterChallenge) s = {s with rip := base + 208} := by
  have dst : s.rip + BitVec.ofNat 64 2 + 5 = base + 208 := by simp [pc,BitVec.add_assoc]
  change step ⟨.jmp (.rel 5),2⟩ s = _
  rw [step_jmp_rel 5 live (dst.symm ▸ target),dst]

end Discv5.OnDatagram.X86_64
