import Proofs.Discv5ShellEndpointARM64Branch

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)

set_option maxRecDepth 6500
set_option maxHeartbeats 2700000

def afterFamily4 (profile : Profile) (s : State) (atIndex : Nat) : State :=
  compare32 (prepared profile s) ((family profile s).zeroExtend 32) 2 (sitePC s.pc atIndex)

def afterFamily6 (profile : Profile) (s : State) (atIndex : Nat) : State :=
  compare32 (afterFamily4 profile s 10) ((family profile s).zeroExtend 32) ((inet6 profile).zeroExtend 32)
    (sitePC s.pc atIndex)

theorem family_dispatch {profile : Profile} {s : State} (entry : Entry profile s)
    (start : Cursor profile s 6 (prepared profile s)) :
    let is4 := family profile s = 2#16
    let is6 := family profile s = (inet6 profile).zeroExtend 16
    let state := if is4 then afterFamily4 profile s 8 else afterFamily6 profile s (if is6 then 12 else 32)
    let trace := [plain s 6, plain s 7] ++ if is4 then [] else [plain s 10, plain s 11]
    Segment profile s.pc (continuation s) (prepared profile s) trace state ∧
      Cursor profile s (if is4 then 8 else if is6 then 12 else 32) state := by
  have reg : (prepared profile s).readReg32 (.gpr 9) = (family profile s).zeroExtend 32 := by
    change ((family profile s).zeroExtend 64).truncate 32 = _
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  obtain ⟨code4, first⟩ :=
    cmp_imm_branch (site := 6) (taken := 10) entry start (.gpr 9) 2 (by decide) (by decide) rfl rfl
  rw [reg] at code4 first
  have cmp4 : ((family profile s).zeroExtend 32 = (2 : BitVec 12).zeroExtend 32) ↔
      family profile s = 2#16 := by
    change (family profile s).zeroExtend 32 = (2#16).zeroExtend 32 ↔ _
    exact widening_preserves _ _ (by decide)
  by_cases is4 : family profile s = 2#16
  · rw [if_pos (cmp4.mpr is4)] at code4 first
    simpa only [is4, if_true, afterFamily4, List.append_nil] using And.intro first code4
  · rw [if_neg (fun hit => is4 (cmp4.mp hit))] at code4 first
    have c10 : Cursor profile s 10 (afterFamily4 profile s 10) := code4
    obtain ⟨code6, second⟩ :=
      cmp_imm_branch (site := 10) (taken := 32) entry c10 (.gpr 9) (inet6 profile) (by decide) (by decide) rfl rfl
    have reg6 : (afterFamily4 profile s 10).readReg32 (.gpr 9) = (family profile s).zeroExtend 32 := reg
    rw [reg6] at code6 second
    have cmp6 : ((family profile s).zeroExtend 32 = (inet6 profile).zeroExtend 32) ↔
        family profile s = (inet6 profile).zeroExtend 16 := by
      have width : ((inet6 profile).zeroExtend 16).zeroExtend 32 = (inet6 profile).zeroExtend 32 :=
        BitVec.setWidth_setWidth (by decide : ¬(16 < 12 ∧ 16 < 32))
      rw [← width]
      exact widening_preserves _ _ (by decide)
    by_cases is6 : family profile s = (inet6 profile).zeroExtend 16
    · rw [if_pos (cmp6.mpr is6)] at code6 second
      simpa only [if_neg is4, if_pos is6, afterFamily4, afterFamily6] using And.intro (first.append second) code6
    · rw [if_neg (fun hit => is6 (cmp6.mp hit))] at code6 second
      simpa only [if_neg is4, if_neg is6, afterFamily4, afterFamily6] using And.intro (first.append second) code6

end Discv5.ShellEndpoint.ARM64
