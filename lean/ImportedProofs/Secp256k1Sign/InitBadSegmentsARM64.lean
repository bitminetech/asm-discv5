import ImportedProofs.Secp256k1Sign.InitBadMemoryARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

def Present (prog : Arm64.Program) :=
  prog.base.toNat % 4 = 0 ∧ 2121024 ≤ prog.base.toNat ∧
  prog.base.toNat + prog.code.length ≤ 2128016 ∧
  ∀ i (hi : i < prog.code.length), contents (prog.base.toNat + i) = prog.code[i]

attribute [local irreducible] segment

private theorem at_segment (r : Image) (j : Nat) (hj : j < (imagesAt keyBase r).code.length) :
    segment r j = (imagesAt keyBase r).code[j] := by
  rw [segment,getElem!_pos (imagesAt keyBase r).code j hj]

private theorem row0 : Present (imagesAt keyBase (.main)) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 328 at hj
  change contents (2121024 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row1 : Present (imagesAt keyBase (.multiply .main)) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 364 at hj
  change contents (2124608 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row2 : Present (imagesAt keyBase (.multiply (.add .parent))) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 952 at hj
  change contents (2124976 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row3 : Present (imagesAt keyBase (.multiply (.double .parent))) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 580 at hj
  change contents (2125936 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row4 : Present (imagesAt keyBase (.affine .wrapper)) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 144 at hj
  change contents (2126528 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row5 : Present (imagesAt keyBase (.affine (.leaf .exponentiate))) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 244 at hj
  change contents (2126672 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row6 : Present (imagesAt keyBase (.affine (.leaf .multiply))) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 896 at hj
  change contents (2126928 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row7 : Present (imagesAt keyBase (.multiply (.add (.field .add)))) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 96 at hj
  change contents (2127824 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row8 : Present (imagesAt keyBase (.multiply (.add (.field .sub)))) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  refine Eq.trans ?_ (at_segment _ _ hj)
  change j < 92 at hj
  change contents (2127920 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

theorem present (r : Image) : Present (imagesAt keyBase r) := by
  cases r with
  | main => exact row0
  | multiply sub =>
    cases sub with
    | main => exact row1
    | add op =>
      cases op with
      | parent => exact row2
      | field kind => cases kind with
        | mul => exact row6
        | add => exact row7
        | sub => exact row8
    | double op =>
      cases op with
      | parent => exact row3
      | field kind => cases kind with
        | mul => exact row6
        | add => exact row7
        | sub => exact row8
  | affine sub =>
    cases sub with
    | wrapper => exact row4
    | leaf kind => cases kind with
      | exponentiate => exact row5
      | multiply => exact row6

end Discv5.Init.ARM64.Example
