import Proofs.Discv5ShellEndpointARM64Dispatch

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)

set_option maxRecDepth 6500
set_option maxHeartbeats 3600000

def afterWide (profile : Profile) (s : State) : State :=
  writeAt (afterFamily6 profile s 12) 11 (s.mem.read64 (input s + 8#64)) (sitePC s.pc 13)

def afterLow (profile : Profile) (s : State) : State :=
  writeAt (afterWide profile s) 12 ((s.mem.read16 (input s + 16#64)).zeroExtend 64) (sitePC s.pc 14)

def afterMarker (profile : Profile) (s : State) : State :=
  writeAt (afterLow profile s) 13 ((s.mem.read16 (input s + 18#64)).zeroExtend 64) (sitePC s.pc 15)

def afterOr (profile : Profile) (s : State) : State :=
  writeAt (afterMarker profile s) 11
    (s.mem.read64 (input s + 8#64) ||| (s.mem.read16 (input s + 16#64)).zeroExtend 64) (sitePC s.pc 16)

def afterPrefix (profile : Profile) (s : State) (i : Nat) : State := (afterOr profile s).setPC (sitePC s.pc i)

def afterMapped (profile : Profile) (s : State) (i : Nat) : State :=
  compare32 (writeAt (afterPrefix profile s 17) 12 65535 (sitePC s.pc 18))
    ((s.mem.read16 (input s + 18#64)).zeroExtend 32) 65535 (sitePC s.pc i)

def mapTrace (s : State) : List Observation :=
  [reading s 12 8 8, reading s 13 16 2, reading s 14 18 2, plain s 15, plain s 16] ++
    if lowPrefix s then [plain s 17, plain s 18, plain s 19] else []

theorem mapped_dispatch {profile : Profile} {s : State} (entry : Entry profile s)
    (start : Cursor profile s 12 (afterFamily6 profile s 12)) :
    let target := if lowPrefix s && mappedTag s then 20 else 26
    let next := if lowPrefix s then afterMapped profile s target else afterPrefix profile s 26
    Segment profile s.pc (continuation s) (afterFamily6 profile s 12) (mapTrace s) next ∧
      Cursor profile s target next := by
  obtain ⟨c13, wide⟩ := cursor_ldr64 entry start 11 8 (by decide) rfl (by decide) rfl
  change Cursor profile s 13 (afterWide profile s) at c13
  obtain ⟨c14, low⟩ := cursor_ldr16 entry c13 12 16 (by decide) rfl (by decide) rfl
  change Cursor profile s 14 (afterLow profile s) at c14
  obtain ⟨c15, tag⟩ := cursor_ldr16 entry c14 13 18 (by decide) rfl (by decide) rfl
  change Cursor profile s 15 (afterMarker profile s) at c15
  have orEffect : (program profile s.pc).evalInst (instructions profile)[15]! (afterMarker profile s) =
      afterOr profile s := by
    let wide := s.mem.read64 (input s + 8#64)
    let low := (s.mem.read16 (input s + 16#64)).zeroExtend 64
    change writeAt (afterMarker profile s) 11 (wide ||| shift64 low .LSL 0) (sitePC s.pc 15 + 4#64) =
      writeAt (afterMarker profile s) 11 (wide ||| low) (sitePC s.pc 16)
    rw [site_advance]
    simp [shift64]
  have or := retire entry ⟨15, by decide⟩ c15.atSite c15.live c15.frame orEffect
  change Segment profile s.pc (continuation s) (afterMarker profile s) [plain s 15] (afterOr profile s) at or
  have c16 : Cursor profile s 16 (afterOr profile s) := ⟨rfl, c15.live, c15.frame⟩
  have branch : (program profile s.pc).evalInst (instructions profile)[16]! (afterOr profile s) =
      afterPrefix profile s (if lowPrefix s then 17 else 26) := by
    change (if (lowPrefix s) != true then (afterOr profile s).setPC (sitePC s.pc 16 + 40#64)
      else (afterOr profile s).setPC (sitePC s.pc 16 + 4#64)) = _
    cases lowPrefix s <;> change (afterOr profile s).setPC _ = (afterOr profile s).setPC _ <;>
      unfold sitePC <;> rw [BitVec.add_assoc] <;> rfl
  have short := retire entry ⟨16, by decide⟩ c16.atSite c16.live c16.frame branch
  change Segment profile s.pc (continuation s) (afterOr profile s) [plain s 16]
    (afterPrefix profile s (if lowPrefix s then 17 else 26)) at short
  have path := wide.append (low.append (tag.append (or.append short)))
  cases prefixValue : lowPrefix s with
  | false =>
    rw [prefixValue] at path
    have ready : Cursor profile s 26 (afterPrefix profile s 26) := ⟨rfl, c16.live, c16.frame⟩
    simpa [mapTrace, prefixValue] using And.intro path ready
  | true =>
    rw [prefixValue] at path
    have c17 : Cursor profile s 17 (afterPrefix profile s 17) := ⟨rfl, c16.live, c16.frame⟩
    obtain ⟨c18, mask⟩ := cursor_mov entry c17 .W32 12 65535 (by decide) rfl
    obtain ⟨selected, selectedTrace⟩ :=
      cmp_reg_branch (taken := 26) entry c18 (.gpr 13) (.gpr 12) (by decide) (by decide) rfl rfl
    have marker : c18.state.readReg32 (.gpr 13) = (s.mem.read16 (input s + 18#64)).zeroExtend 32 := by
      change ((s.mem.read16 (input s + 18#64)).zeroExtend 64).truncate 32 = _
      exact BitVec.setWidth_setWidth_of_le _ (by decide)
    have maskIs : c18.state.readReg32 (.gpr 12) = 65535#32 := rfl
    rw [marker, maskIs] at selected selectedTrace
    have cmp : ((s.mem.read16 (input s + 18#64)).zeroExtend 32 = 65535#32) ↔ mappedTag s = true := by
      unfold mappedTag
      rw [beq_iff_eq]
      change (s.mem.read16 (input s + 18#64)).zeroExtend 32 = (65535#16).zeroExtend 32 ↔ _
      exact widening_preserves _ _ (by decide)
    cases markerValue : mappedTag s
    · rw [if_neg (fun matchWord => by have h := cmp.mp matchWord; simp [markerValue] at h)] at selected selectedTrace
      simpa [mapTrace, prefixValue, markerValue, afterMapped, List.append_assoc] using
        And.intro (path.append (mask.append selectedTrace)) selected
    · rw [if_pos (cmp.mpr markerValue)] at selected selectedTrace
      simpa [mapTrace, prefixValue, markerValue, afterMapped, List.append_assoc] using
        And.intro (path.append (mask.append selectedTrace)) selected

end Discv5.ShellEndpoint.ARM64
