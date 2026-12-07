import Proofs.Discv5ENRTextDecodeRISCV64PadClass

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def padOdd (length : Address) : Bool := Guard.different.test (length &&& 1#64) 0
def padFits (rank length : Address) : Bool :=
  Guard.equal.test (rank &&& (if padOdd length then 3#64 else 15#64)) 0

def padMaskTrace (base length rank : Address) : List PublicAccess :=
  pcEvents base [406, 410] ++
    if padOdd length then pcEvents base [424, 428]
    else pcEvents base ([414, 418] ++ if padFits rank length then [422] else [])

theorem pad_mask {p : Placement} {s t : Machine} {base input output length rank : Address}
    (start : PadAt p s t base output 134) (platform : LinuxPlatform p s base input output)
    (knownLength : GPR.x19.get t = some length) (knownRank : GPR.x28.get t = some rank) :
    ∃ u, PadPath base t (padMaskTrace base length rank) u ∧
      PadAt p s u base output (if padFits rank length then 141 else 106) := by
  obtain ⟨r0, a⟩ := start.mask (j:=135) platform .x19 .x5 1 length rfl knownLength rfl rfl
  let aState := linear t .x5 (length &&& 1#64) (sitePC base 135)
  let bState := padBranch aState (sitePC base 136) (sitePC base 139) (padOdd length)
  have counter := linear_get_same t .x5 (length &&& 1#64) (sitePC base 135) (by decide)
  obtain ⟨r1, b⟩ := a.jumpBranch (yes:=139) (no:=136) platform .different .x5 .x0 14
    (length &&& 1#64) 0 rfl counter rfl rfl rfl rfl
  change PadAt p s bState base output (if padOdd length then 139 else 136) at b
  have previous := (PadPath.write (.inl rfl) r0).trans (PadPath.branch r1)
  have rankB : GPR.x28.get bState = some rank :=
    (padBranch_get aState _ _ _ .x28).trans ((linear_get_other t .x5 .x28 _ _ (by decide)).trans knownRank)
  cases odd : padOdd length with
  | true =>
    simp only [odd, Bool.true_eq, ↓reduceIte] at b
    obtain ⟨r2, c⟩ := b.mask (j:=140) platform .x28 .x28 3 rank rfl rankB rfl rfl
    have value := linear_get_same bState .x28 (rank &&& 3#64) (sitePC base 140) (by decide)
    obtain ⟨r3, d⟩ := c.jumpBranch (yes:=106) (no:=141) platform .different .x28 .x0 (-102)
      (rank &&& 3#64) 0 rfl value rfl rfl rfl rfl
    let cState := linear bState .x28 (rank &&& 3#64) (sitePC base 140)
    let dState := padBranch cState (sitePC base 141) (sitePC base 106)
      (Guard.different.test (rank &&& 3#64) 0)
    refine ⟨dState, ?_, ?_⟩
    · simpa [padMaskTrace, odd, pcEvents] using
        previous.trans ((PadPath.write (.inr (.inr (.inl rfl))) r2).trans (PadPath.branch r3))
    · by_cases fits : (rank &&& 3#64) = 0#64 <;>
        simpa [padFits, odd, Guard.test, fits, dState, cState] using d
  | false =>
    simp only [odd, Bool.false_eq_true, ↓reduceIte] at b
    obtain ⟨r2, c⟩ := b.mask (j:=137) platform .x28 .x28 15 rank rfl rankB rfl rfl
    have value := linear_get_same bState .x28 (rank &&& 15#64) (sitePC base 137) (by decide)
    obtain ⟨r3, d⟩ := c.jumpBranch (yes:=106) (no:=138) platform .different .x28 .x0 (-92)
      (rank &&& 15#64) 0 rfl value rfl rfl rfl rfl
    have middle := previous.trans
      ((PadPath.write (.inr (.inr (.inl rfl))) r2).trans (PadPath.branch r3))
    let cState := linear bState .x28 (rank &&& 15#64) (sitePC base 137)
    let dState := padBranch cState (sitePC base 138) (sitePC base 106)
      (Guard.different.test (rank &&& 15#64) 0)
    by_cases fits : (rank &&& 15#64) = 0#64
    · have dj : PadAt p s dState base output 138 := by simpa [Guard.test, fits, dState, cState] using d
      obtain ⟨r4, e⟩ := dj.jump (j:=141) platform 10 rfl rfl rfl
      let eState := padBranch dState
        (sitePC base 138 + BitVec.ofNat 64 (siteAt 138).encoding.width) (sitePC base 141) true
      refine ⟨eState, ?_, ?_⟩
      · simpa [padMaskTrace, padFits, odd, Guard.test, fits, eState, dState, cState, pcEvents] using middle.trans (PadPath.branch r4)
      · simpa [padFits, odd, Guard.test, fits, eState, dState, cState, eState] using e
    · exact ⟨_, by simpa [padMaskTrace, padFits, odd, Guard.test, fits, pcEvents] using middle,
        by simpa [padFits, odd, Guard.test, fits, dState, cState] using d⟩

end Discv5.ENRTextDecode.RISCV64
