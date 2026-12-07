import Proofs.Discv5ShellEndpointARM64Finish

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)

set_option maxRecDepth 7500
set_option maxHeartbeats 4000000

def is4 (profile : Profile) (s : State) : Prop := family profile s = 2#16
def is6 (profile : Profile) (s : State) : Prop := family profile s = (inet6 profile).zeroExtend 16

instance (profile : Profile) (s : State) : Decidable (is4 profile s) := inferInstanceAs (Decidable (_ = _))
instance (profile : Profile) (s : State) : Decidable (is6 profile s) := inferInstanceAs (Decidable (_ = _))

def ready4 (profile : Profile) (s : State) : State :=
  (writeAt (afterFamily4 profile s 8) 11 ((s.mem.read32 (input s + 4#64)).zeroExtend 64)
    (sitePC s.pc 9)).setPC (sitePC s.pc 21)

def readyMapped (profile : Profile) (s : State) : State :=
  writeAt (afterMapped profile s 20) 11 ((s.mem.read32 (input s + 20#64)).zeroExtend 64) (sitePC s.pc 21)

def ready6 (profile : Profile) (s : State) : State :=
  if lowPrefix s then afterMapped profile s 26 else afterPrefix profile s 26

def nativeTrace (profile : Profile) (s : State) : List Observation :=
  prepareTrace profile s ++ [plain s 6, plain s 7] ++
    if is4 profile s then [reading s 8 4 4, plain s 9] ++ tail4 s
    else [plain s 10, plain s 11] ++
      if is6 profile s then mapTrace s ++
        if lowPrefix s && mappedTag s then [reading s 20 20 4] ++ tail4 s else tail6 s
      else tail0 s

def nativeState (profile : Profile) (s : State) : State :=
  if is4 profile s then returned4 s (ready4 profile s)
  else if is6 profile s then
    if lowPrefix s && mappedTag s then returned4 s (readyMapped profile s) else returned6 s (ready6 profile s)
  else returned0 s (afterFamily6 profile s 32)

private theorem prepare4 {profile : Profile} {s : State} (entry : Entry profile s)
    (start : Cursor profile s 8 (afterFamily4 profile s 8)) :
    Segment profile s.pc (continuation s) (afterFamily4 profile s 8) [reading s 8 4 4, plain s 9] (ready4 profile s) ∧
      Cursor profile s 21 (ready4 profile s) := by
  obtain ⟨c9, addr⟩ := cursor_ldr32 entry start 11 4 (by decide) rfl (by decide) rfl
  have effect : (program profile s.pc).evalInst (instructions profile)[9]! c9.state = ready4 profile s := by
    change c9.state.setPC (sitePC s.pc 9 + 48#64) = _
    unfold ready4 sitePC
    rw [BitVec.add_assoc]
    rfl
  have jump := retire entry ⟨9, by decide⟩ c9.atSite c9.live c9.frame effect
  change Segment profile s.pc (continuation s) c9.state [plain s 9] (ready4 profile s) at jump
  exact ⟨addr.append jump, ⟨rfl, c9.live, c9.frame⟩⟩

theorem run {profile : Profile} {s : State} (entry : Entry profile s) :
    Completed profile s.pc (continuation s) s (nativeTrace profile s) (nativeState profile s) ∧
      Frame s (nativeState profile s) := by
  obtain ⟨front, start⟩ := prepare entry
  obtain ⟨dispatch, ready⟩ := family_dispatch entry start
  unfold nativeState nativeTrace
  by_cases four : is4 profile s
  · have fourRaw : family profile s = 2#16 := four
    simp only [fourRaw, if_true, List.append_nil] at dispatch ready
    obtain ⟨path, ip⟩ := prepare4 entry ready
    obtain ⟨tail, frame⟩ := finish4 entry ip rfl rfl
    have completed := front.append (dispatch.append (path.append tail))
    refine ⟨?_, by simpa only [if_pos four] using frame⟩
    simpa only [if_pos four, List.append_assoc, List.cons_append, List.nil_append] using completed.finish rfl
  · have fourRaw : family profile s ≠ 2#16 := four
    simp only [fourRaw, if_false] at dispatch ready
    by_cases six : is6 profile s
    · have sixRaw : family profile s = (inet6 profile).zeroExtend 16 := six
      simp only [sixRaw, if_true] at dispatch ready
      obtain ⟨mapped, next⟩ := mapped_dispatch entry ready
      cases route : lowPrefix s && mappedTag s
      · simp only [route, Bool.false_eq_true, if_false] at next mapped
        change Cursor profile s 26 (ready6 profile s) at next
        have src : (ready6 profile s).readReg64 .x0 = input s := by
          unfold ready6
          split <;> rfl
        have dst : (ready6 profile s).readReg64 .x1 = output s := by
          unfold ready6
          split <;> rfl
        have link : (ready6 profile s).readReg64 .lr = continuation s := by
          unfold ready6
          split <;> rfl
        obtain ⟨tail, frame⟩ := finish6 entry next src dst link
        have completed := front.append (dispatch.append (mapped.append tail))
        refine ⟨?_, by simpa only [if_neg four, if_pos six, route, Bool.false_eq_true, if_false] using frame⟩
        simpa only [if_neg four, if_pos six, route, Bool.false_eq_true, if_false,
          List.append_assoc, List.cons_append, List.nil_append] using completed.finish rfl
      · have prefixValue : lowPrefix s = true := (Bool.and_eq_true_iff.mp route).1
        simp only [if_pos prefixValue, if_pos route] at next mapped
        obtain ⟨c21, ip⟩ := cursor_ldr32 entry next 11 20 (by decide) rfl (by decide) rfl
        change Cursor profile s 21 (readyMapped profile s) at c21
        obtain ⟨tail, frame⟩ := finish4 entry c21 rfl rfl
        have completed := front.append (dispatch.append (mapped.append (ip.append tail)))
        refine ⟨?_, by simpa only [if_neg four, if_pos six, route, if_true] using frame⟩
        simpa only [if_neg four, if_pos six, route, if_true, List.append_assoc, List.cons_append,
          List.nil_append] using completed.finish rfl
    · have sixRaw : family profile s ≠ (inet6 profile).zeroExtend 16 := six
      simp only [sixRaw, if_false] at dispatch ready
      obtain ⟨tail, frame⟩ := finish0 entry ready rfl
      have completed := front.append (dispatch.append tail)
      refine ⟨?_, by simpa only [if_neg four, if_neg six] using frame⟩
      simpa only [if_neg four, if_neg six, List.append_assoc, List.cons_append, List.nil_append] using completed.finish rfl

end Discv5.ShellEndpoint.ARM64
