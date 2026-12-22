import ImportedProofs.Secp256k1Sign.StepShellRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def shellPath (k : Word) :=
  if k < 7 then (shellLow.map ordinary)
  else if 8 < k then (shellLow.map ordinary) ++ (shellHigh.map ordinary)
  else (shellLow.map ordinary) ++ (shellHigh.map ordinary) ++ (shellSize.map ordinary)

theorem shell_effect (s : CPU) (base : Word) (pc : s.pc = base+330) :
    let u := execute (shellPath (s.reg 7)) s
    u.pc = base + (if 7 ≤ (s.reg 7).toNat ∧ (s.reg 7).toNat ≤ 8 ∧ 24 ≤ (s.reg 6).toNat
      then 348 else 530) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  obtain ⟨first,r,d,e,m⟩ := shell_low s base pc
  unfold shellPath
  by_cases low : s.reg 7 < 7
  · rw [if_pos low]
    rw [if_pos low] at first
    rw [BitVec.lt_def] at low
    change _ < 7 at low
    exact ⟨by rw [if_neg (by omega),first],r,e,m⟩
  rw [if_neg low]
  rw [if_neg low] at first
  obtain ⟨second,a,b,c,f⟩ := shell_high _ base first
  rw [d] at second
  by_cases high : 8 < s.reg 7
  · rw [if_pos high,run_append]
    rw [if_pos high] at second
    rw [BitVec.lt_def] at high
    change 8 < _ at high
    exact ⟨by rw [if_neg (by omega),second],a.trans r,c.trans e,m.trans f⟩
  rw [if_neg high,run_append,run_append]
  rw [if_neg high] at second
  obtain ⟨last,l,o,v,g⟩ := shell_size _ base second
  rw [a,r] at last
  refine ⟨?_,l.trans (a.trans r),v.trans (c.trans e),(m.trans f).trans g⟩
  rw [last]
  simp [BitVec.lt_def] at low high ⊢
  split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
