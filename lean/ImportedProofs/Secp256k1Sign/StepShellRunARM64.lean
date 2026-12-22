import ImportedProofs.Secp256k1Sign.StepShellARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def shellPath (k : Word) :=
  if k < 7 then shellLow
  else if 8 < k then shellLow ++ shellHigh
  else shellLow ++ shellHigh ++ shellSize

theorem shell_effect (s : State) (base : Word) (pc : s.pc = base+420) :
    let u := runDecoded (shellPath (s.readReg64 .x11)) s
    u.pc = base + (if 7 ≤ (s.readReg64 .x11).toNat ∧ (s.readReg64 .x11).toNat ≤ 8 ∧ 24 ≤ (s.readReg64 .x10).toNat
      then 444 else 680) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  obtain ⟨first,r,d,e,m⟩ := shell_low s base pc
  unfold shellPath
  by_cases low : s.readReg64 .x11 < 7
  · rw [if_pos low]
    rw [if_pos low] at first
    rw [BitVec.lt_def] at low
    change _ < 7 at low
    exact ⟨by rw [if_neg (by omega),first],r,d,e,m⟩
  rw [if_neg low]
  rw [if_neg low] at first
  obtain ⟨second,a,b,c,f⟩ := shell_high _ base first
  have tag : (runDecoded shellLow s).readReg64 .x11 = s.readReg64 .x11 := by
    simp only [State.readReg64,r]
  rw [tag] at second
  by_cases high : 8 < s.readReg64 .x11
  · rw [if_pos high,run_append]
    rw [if_pos high] at second
    rw [BitVec.lt_def] at high
    change 8 < _ at high
    exact ⟨by rw [if_neg (by omega),second],a.trans r,b.trans d,c.trans e,f.trans m⟩
  rw [if_neg high,run_append,run_append]
  rw [if_neg high] at second
  obtain ⟨last,l,o,v,g⟩ := shell_size _ base second
  have len : (runDecoded shellHigh (runDecoded shellLow s)).readReg64 .x10 = s.readReg64 .x10 := by
    simp only [State.readReg64,a,r]
  rw [len] at last
  refine ⟨?_,l.trans (a.trans r),o.trans (b.trans d),v.trans (c.trans e),g.trans (f.trans m)⟩
  rw [last]
  simp [BitVec.lt_def] at low high ⊢
  split_ifs <;> first | rfl | omega

end Discv5.Step.ARM64
