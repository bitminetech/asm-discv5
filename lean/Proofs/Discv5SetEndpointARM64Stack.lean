import Proofs.Discv5SetEndpointARM64Replay
import Proofs.Discv5BucketARM64Saved

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_append)
open Discv5.Bucket.ARM64 (read32_agrees offset_in write64_bytes wordBytes savePair sp_aligned)

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

theorem stack_pointer_nat {s : State} (entry : Entry s) :
    (stack s).base.toNat = s.sp.toNat - 208 := by
  exact BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {s : State} (entry : Entry s) : (stack s).Valid := by
  change (stack s).base.toNat + 208 ≤ 2^64
  rw [stack_pointer_nat entry]
  have bound := s.sp.isLt
  omega

theorem local_base (s : State) : localSP s = (stack s).base+96#64 := by
  unfold localSP stack
  rw [show 208#64 = 112#64+96#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]

theorem local_aligned {s : State} (entry : Entry s) : (localSP s).toNat % 16 = 0 := by
  have high := entry.stackLower
  have aligned := entry.stackAligned
  unfold localSP
  rw [BitVec.toNat_sub_of_le (by change 112 ≤ s.sp.toNat; omega)]
  change (s.sp.toNat-112)%16 = 0
  omega

theorem split_grant {s : State} (entry : Entry s) (off width : Nat) (fit : off+width ≤ 208) :
    s.mem.canWrite ((stack s).base+BitVec.ofNat 64 off) width = true := by
  have whole := entry.writeGrant (stack s) (by simp [writeRegions])
  change s.mem.canWrite (stack s).base 208 = true at whole
  unfold Memory.canWrite at whole ⊢
  have split : 208 = off+(width+(208-off-width)) := by omega
  rw [split,allPerm_split (p:=off)] at whole
  have tail := (Bool.and_eq_true_iff.mp whole).2
  rw [allPerm_split (p:=width)] at tail
  exact (Bool.and_eq_true_iff.mp tail).1

theorem local_grant {s : State} (entry : Entry s) (off width : Nat) (fit : off+width ≤ 112) :
    s.mem.canWrite (localSP s+BitVec.ofNat 64 off) width = true := by
  rw [local_base,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]
  exact split_grant entry (96+off) width (by omega)

theorem retire_inside {s u t : State} (entry : Entry s) (i : Site)
    (loaded : ImageLoaded s.pc u.mem) (live : u.status = .Running) (pc : u.pc = sitePC s.pc i)
    (step : (program s.pc).evalInst instructions[i.val]! u = t) :
    Replay s.pc (continuation s) u [.caller (observe u instructions[i.val]!)] t := by
  apply retire i loaded live _ pc step
  intro eq
  apply entry.returnOutside (callerCode s) (by simp [textRegions])
  rw [← eq,pc]
  apply offset_in (entry.codeValid (callerCode s) (by simp [textRegions]))
  change 4*i.val < 236
  have := i.isLt
  omega

def firstPush (s : State) : State :=
  ((savePair s (localSP s) (.gpr 29) .lr).writeReg64 .sp (localSP s)).advancePC

theorem first_push {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) s [.caller ⟨s.pc,none,some (localSP s,16)⟩] (firstPush s) := by
  have aligns := sp_aligned entry.stackAligned
  have left : s.mem.canWrite (localSP s) 8 = true := by
    simpa using local_grant entry 0 8 (by decide)
  have right := local_grant entry 8 8 (by decide)
  have step : (program s.pc).evalInst instructions[0]! s = firstPush s := by
    change (if !s.spAligned then _ else _) = _
    rw [aligns]
    change (if !(s.mem.canWrite (s.sp+(-112#64)) 8 && s.mem.canWrite (s.sp+(-112#64)+8) 8)
      then _ else _) = _
    rw [← BitVec.sub_eq_add_neg]
    change (if !(s.mem.canWrite (localSP s) 8 && s.mem.canWrite (localSP s+BitVec.ofNat 64 8) 8)
      then _ else _) = _
    rw [left,right]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
    rw [show s.readReg64 .sp = s.sp from rfl]
    change ((savePair s (s.sp+(-112#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp+(-112#64))).advancePC = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have replay := retire_inside entry 0 entry.callerImage entry.running ((BitVec.add_zero _).symm) step
  change Replay s.pc (continuation s) s [.caller ⟨s.pc,none,some (s.sp+(-112#64),16)⟩] _ at replay
  rw [← BitVec.sub_eq_add_neg] at replay
  exact replay

end Discv5.SetEndpoint.ARM64
