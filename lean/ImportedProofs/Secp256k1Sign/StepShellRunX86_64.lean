import ImportedProofs.Secp256k1Sign.StepShellX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def shellPath (k : Word) :=
  if k < 7 then shellLow
  else if 8 < k then shellLow ++ shellHigh
  else shellLow ++ shellHigh ++ shellSize

theorem shell_effect (s : Cpu) (base : Word) (pc : s.rip = base+448)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let u := execute (shellPath (s.regs.rcx)) s
    u.rip = base + (if 7 ≤ (s.regs.rcx).toNat ∧ (s.regs.rcx).toNat ≤ 8 ∧ 24 ≤ (s.regs.rdx).toNat
      then 478 else 710) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  obtain ⟨first,r,d,e,m⟩ := shell_low s base pc live target
  unfold shellPath
  by_cases low : s.regs.rcx < 7
  · rw [if_pos low]
    rw [if_pos low] at first
    rw [BitVec.lt_def] at low
    change _ < 7 at low
    exact ⟨by rw [if_neg (by omega),first],r,d,e,m⟩
  rw [if_neg low]
  rw [if_neg low] at first
  obtain ⟨second,a,b,c,f⟩ := shell_high _ base first d target
  rw [r] at second
  by_cases high : 8 < s.regs.rcx
  · rw [if_pos high,execute_append]
    rw [if_pos high] at second
    rw [BitVec.lt_def] at high
    change 8 < _ at high
    exact ⟨by rw [if_neg (by omega),second],a.trans r,b,c.trans e,f.trans m⟩
  rw [if_neg high,execute_append,execute_append]
  rw [if_neg high] at second
  obtain ⟨last,l,o,v,g⟩ := shell_size _ base second b target
  rw [a,r] at last
  refine ⟨?_,l.trans (a.trans r),o,v.trans (c.trans e),g.trans (f.trans m)⟩
  rw [last]
  simp [BitVec.lt_def] at low high ⊢
  split_ifs <;> first | rfl | omega

end Discv5.Step.X86_64
