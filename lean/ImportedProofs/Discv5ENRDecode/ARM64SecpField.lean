import ImportedProofs.Discv5ENRDecode.ARM64DispatchKey

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def secpFieldMemory (s : State) : Memory :=
  if s.readReg64 .x11 = 33#64 then
    s.mem.writeBytes (s.readReg64 .x21 + 32#64)
      (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x10) 33)
  else s.mem

/-- Handle a recognized secp256k1 name. Wrong widths fail before the
payload copy, while the valid width publishes all key bytes and the mask. -/
theorem publishSecpField {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x390) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (disp : target .copy - (base + 0x3a4) = imm.signExtend 64 <<< 2)
    (entry : s.readReg64 .x11 = 33#64 →
      Discv5.Copy.ARM64.Cursor (target .copy) (base + 0x3a8)
        (secpCopyEntry base target (secpValueWidth base s)) 33)
    (apart : ∀ i < (program base target).code.length,
      ¬ Discv5.Zero.ARM64.Within (s.readReg64 .x21 + 32#64) 33 (base + BitVec.ofNat 64 i)) :
    ∃ t, Steps (program base target) s t ∧
      t.pc = (base + if s.readReg64 .x11 = 33#64 then 0x3b0 else 0x494) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.readReg64 .x0 = 4 ∧
      t.readReg64 .x28 = (if s.readReg64 .x11 = 33#64 then s.readReg64 .x28 ||| 2#64 else s.readReg64 .x28) ∧
      t.mem = secpFieldMemory s ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 →
        r ≠ 28#5 → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let a := secpValueWidth base s
  have sa : Steps (program base target) s a := secpValueWidth_steps pc live loaded
  have apc : a.pc = (base + if s.readReg64 .x11 = 33#64 then 0x398 else 0x494) := rfl
  by_cases fit : s.readReg64 .x11 = 33#64
  · rw [if_pos fit] at apc
    obtain ⟨t, atPath, tpc, tl, tsp, tcode, tmask, tm, tk⟩ :=
      publishSecpKey (base := base) (target := target) (s := a) apc live loaded disp (entry fit) apart
    refine ⟨t, appendSteps sa atPath, ?_, tl, tsp, tcode, ?_, ?_, tk⟩
    · rw [if_pos fit]; exact tpc
    · rw [if_pos fit]; exact tmask
    · exact tm.trans (if_pos fit).symm
  · refine ⟨a, sa, ?_, live, rfl, status, ?_, (if_neg fit).symm, fun _ _ _ _ _ _ _ => rfl⟩
    · rw [if_neg fit] at apc ⊢; exact apc
    · rw [if_neg fit]; rfl

end Discv5.ENRDecode.ARM64
