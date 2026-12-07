import Proofs.Discv5ENRTextDecodeRISCV64PadPath

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def padUpper (byte : BitVec 8) : Bool :=
  Guard.below.test (byte.zeroExtend 64 + (-65#64)) 26

def padLower (byte : BitVec 8) : Bool :=
  Guard.notBelow.test (byte.zeroExtend 64) 97

def padDigitReject (byte : BitVec 8) : Bool :=
  Guard.below.test 57 (byte.zeroExtend 64)

def padReject (byte : BitVec 8) : Bool :=
  !padUpper byte && !padLower byte && padDigitReject byte

def padRank (byte : BitVec 8) : Address :=
  if padUpper byte then byte.zeroExtend 64 + (-65#64)
  else if padLower byte then byte.zeroExtend 64 + (-71#64)
  else byte.zeroExtend 64 + 4#64

def padClassTrace (base : Address) (byte : BitVec 8) : List PublicAccess :=
  pcEvents base [372, 376, 378] ++
    if padUpper byte then [] else pcEvents base [382, 386, 390] ++
      if padLower byte then [] else pcEvents base [394, 398, 402]

theorem pad_classify {p : Placement} {s t : Machine} {base input output : Address}
    (start : PadAt p s t base output 125) (platform : LinuxPlatform p s base input output)
    (byte : BitVec 8) (loaded : GPR.x7.get t = some (byte.zeroExtend 64)) :
    ∃ u, PadPath base t (padClassTrace base byte) u ∧
      PadAt p s u base output (if padReject byte then 106 else 134) ∧
      (padReject byte = false → GPR.x28.get u = some (padRank byte)) := by
  let value := byte.zeroExtend 64
  obtain ⟨r0, a⟩ := start.immediate (j := 126) platform .x7 .x28 (-65#12) value rfl loaded rfl rfl
  obtain ⟨r1, b⟩ := a.immediate (j := 127) platform .x0 .x29 26 0 rfl rfl rfl rfl
  let aState := linear t .x28 (value + (-65#64)) (sitePC base 126)
  let bState := linear aState .x29 26 (sitePC base 127)
  let cState := padBranch bState (sitePC base 128) (sitePC base 134) (padUpper byte)
  have rankA : GPR.x28.get bState = some (value + (-65#64)) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide))
  have limitA : GPR.x29.get bState = some 26 := linear_get_same _ _ _ _ (by decide)
  obtain ⟨r2, c⟩ := b.jumpBranch (yes := 134) (no := 128) platform .below .x28 .x29 28
    (value + (-65#64)) 26 rfl rankA limitA rfl rfl rfl
  change PadAt p s _ base output (if padUpper byte then 134 else 128) at c
  have prior := (PadPath.write (.inr (.inr (.inl rfl))) r0).trans
    ((PadPath.write (.inr (.inr (.inr rfl))) r1).trans (PadPath.branch r2))
  cases up : padUpper byte with
  | true =>
    simp only [up, Bool.true_eq, ↓reduceIte] at c
    refine ⟨cState, ?_, ?_, ?_⟩
    · simpa only [padClassTrace, up, Bool.true_eq, ↓reduceIte, List.append_nil] using prior
    · simpa [padReject, up] using c
    · intro _
      have kept := (padBranch_get bState (sitePC base 128) (sitePC base 134) (padUpper byte) .x28).trans rankA
      have eq : padRank byte = value + (-65#64) := by simp [padRank, up, value]
      exact kept.trans (congrArg some eq.symm)
  | false =>
    simp only [up, Bool.false_eq_true, ↓reduceIte] at c
    have char : GPR.x7.get cState = some value := by
      dsimp only [cState, bState, aState]
      rw [padBranch_get, linear_get_other _ _ _ _ _ (by decide : GPR.x7 ≠ .x29),
        linear_get_other _ _ _ _ _ (by decide : GPR.x7 ≠ .x28)]
      exact loaded
    obtain ⟨r3, d⟩ := c.immediate (j := 129) platform .x7 .x28 (-71#12) value rfl char rfl rfl
    obtain ⟨r4, e⟩ := d.immediate (j := 130) platform .x0 .x29 97 0 rfl rfl rfl rfl
    let dState := linear cState .x28 (value + (-71#64)) (sitePC base 129)
    let eState := linear dState .x29 97 (sitePC base 130)
    let fState := padBranch eState (sitePC base 131) (sitePC base 134) (padLower byte)
    have charE : GPR.x7.get eState = some value :=
      (linear_get_other _ _ _ _ _ (by decide)).trans
        ((linear_get_other _ _ _ _ _ (by decide)).trans char)
    have limitE : GPR.x29.get eState = some 97 := linear_get_same _ _ _ _ (by decide)
    obtain ⟨r5, f⟩ := e.jumpBranch (yes := 134) (no := 131) platform .notBelow .x7 .x29 16
      value 97 rfl charE limitE rfl rfl rfl
    change PadAt p s _ base output (if padLower byte then 134 else 131) at f
    have middle := (PadPath.write (.inr (.inr (.inl rfl))) r3).trans
      ((PadPath.write (.inr (.inr (.inr rfl))) r4).trans (PadPath.branch r5))
    cases lo : padLower byte with
    | true =>
      simp only [lo, Bool.true_eq, ↓reduceIte] at f
      refine ⟨fState, ?_, ?_, ?_⟩
      · simpa [padClassTrace, up, lo, pcEvents] using prior.trans middle
      · simpa [padReject, up, lo] using f
      · intro _
        have kept := (padBranch_get eState (sitePC base 131) (sitePC base 134) (padLower byte) .x28).trans
          ((linear_get_other dState .x29 .x28 97 (sitePC base 130) (by decide)).trans
            (linear_get_same cState .x28 (value + (-71#64)) (sitePC base 129) (by decide)))
        have eq : padRank byte = value + (-71#64) := by simp [padRank, up, lo, value]
        exact kept.trans (congrArg some eq.symm)
    | false =>
      simp only [lo, Bool.false_eq_true, ↓reduceIte] at f
      have charF : GPR.x7.get fState = some value := (padBranch_get _ _ _ _ .x7).trans charE
      obtain ⟨r6, g⟩ := f.immediate (j := 132) platform .x7 .x28 4 value rfl charF rfl rfl
      obtain ⟨r7, h⟩ := g.immediate (j := 133) platform .x0 .x29 57 0 rfl rfl rfl rfl
      let gState := linear fState .x28 (value + 4#64) (sitePC base 132)
      let hState := linear gState .x29 57 (sitePC base 133)
      have charH : GPR.x7.get hState = some value :=
        (linear_get_other _ _ _ _ _ (by decide)).trans
          ((linear_get_other _ _ _ _ _ (by decide)).trans charF)
      have limitH : GPR.x29.get hState = some 57 := linear_get_same _ _ _ _ (by decide)
      obtain ⟨r8, j⟩ := h.jumpBranch (yes := 106) (no := 134) platform .below .x29 .x7 (-76)
        57 value rfl limitH charH rfl rfl rfl
      have tail := (PadPath.write (.inr (.inr (.inl rfl))) r6).trans
        ((PadPath.write (.inr (.inr (.inr rfl))) r7).trans (PadPath.branch r8))
      refine ⟨padBranch hState (sitePC base 134) (sitePC base 106) (padDigitReject byte), ?_, ?_, ?_⟩
      · simpa [padClassTrace, up, lo, pcEvents] using prior.trans (middle.trans tail)
      · simpa only [padReject, padDigitReject, up, lo, Bool.not_false, Bool.true_and] using j
      · intro _
        have kept := (padBranch_get hState (sitePC base 134) (sitePC base 106) (padDigitReject byte) .x28).trans
          ((linear_get_other gState .x29 .x28 57 (sitePC base 133) (by decide)).trans
            (linear_get_same fState .x28 (value + 4#64) (sitePC base 132) (by decide)))
        have eq : padRank byte = value + 4#64 := by simp [padRank, up, lo, value]
        exact kept.trans (congrArg some eq.symm)

end Discv5.ENRTextDecode.RISCV64
