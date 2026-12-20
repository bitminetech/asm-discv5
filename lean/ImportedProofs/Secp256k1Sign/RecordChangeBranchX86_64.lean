import ImportedProofs.Secp256k1Sign.RecordChangeCodeX86_64

namespace Discv5.RecordChange.X86_64

open X86

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

def checkStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def jumpStatus (built : Bool) : Instr := ⟨.jcc .ne (if built then 10 else 31),2⟩

theorem status_decoded (built : Bool) :
    decodeAt (if built then 113 else 96) = some checkStatus ∧
    decodeAt (if built then 116 else 99) = some (jumpStatus built) := by
  cases built <;> decide +kernel

theorem status_effect (s : Cpu) (built : Bool) (base : Val)
    (live : s.ms = none) (pc : s.rip = base + (if built then 113 else 96))
    (target : canonical (base + (if built then 128 else 132)) = true) :
    let t := step (jumpStatus built) (step checkStatus s)
    t.rip = base + (if s.regs.rax = 0 then (if built then 118 else 101)
        else (if built then 128 else 132)) ∧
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
  have dst : q.rip + BitVec.ofNat 64 2 + (if built then 10 else 31) =
      base + (if built then 128 else 132) := by
    rw [ip,pc]; cases built <;> simp [BitVec.add_assoc]
  dsimp only
  rw [jumpStatus,step_jcc .ne _ ok (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.rax = 0
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,ok,regs,mem,df⟩
    change q.rip + 2 = _
    rw [ip,pc]; cases built <;> simp [BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,ok,regs,mem,df⟩

end Discv5.RecordChange.X86_64
