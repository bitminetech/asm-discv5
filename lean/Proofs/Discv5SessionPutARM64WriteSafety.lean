import Proofs.Discv5SessionPutARM64WriteView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Address-only frame policy at the initial caller entry. `untouched` names
bytes preserved by the checked lookup and copy calls. -/
structure WriteSafety (base : Address) (s : State) (slot : Address) (untouched : Address → Prop) : Prop where
  code : ∀ (i : Site) (j : Nat), j < 4 → untouched (sitePC base i + BitVec.ofNat 64 j)
  rd0 : ∀ i < 8, untouched (s.readReg64 .x3+BitVec.ofNat 64 i)
  rd1 : ∀ i < 8, untouched (s.readReg64 .x3+8#64+BitVec.ofNat 64 i)
  rd2 : ∀ i < 8, untouched (s.readReg64 .x4+BitVec.ofNat 64 i)
  rd3 : ∀ i < 8, untouched (s.readReg64 .x4+8#64+BitVec.ofNat 64 i)
  writes : ∀ off ∈ [64,72,80,88,96,104], ∀ i < 8, untouched (slot+BitVec.ofNat 64 off+BitVec.ofNat 64 i)
  clock : ∀ i < 8, untouched (s.readReg64 .x0+24#64+BitVec.ofNat 64 i)
  saved : ∀ j < 12, ∀ i < 8, untouched ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i)

theorem write_frame_safe_of_original {base : Address} (s w : State) (slot : Address)
    (untouched : Address → Prop) (h : WriteSafety base s slot untouched)
    (sp : w.sp = (Discv5.Bucket.ARM64.stack s).base)
    (r21 : w.readReg64 (.gpr 21) = s.readReg64 .x3)
    (r22 : w.readReg64 (.gpr 22) = s.readReg64 .x4)
    (r23 : w.readReg64 (.gpr 23) = slot)
    (r28 : w.readReg64 (.gpr 28) = s.readReg64 .x0) :
    WriteFrameSafe base w untouched := by
  exact ⟨h.code, by simpa only [r21] using h.rd0, by simpa only [r21] using h.rd1,
    by simpa only [r22] using h.rd2, by simpa only [r22] using h.rd3,
    by simpa only [r23] using h.writes, by simpa only [r28] using h.clock,
    by simpa only [sp] using h.saved⟩
end Discv5.SessionPut.ARM64
