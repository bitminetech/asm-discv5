import ImportedProofs.Secp256k1Sign.InitBadMemoryX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

def Present (base : Address) (chunks : List (Array UInt8)) : Prop :=
  2121728 ≤ base.toNat ∧ base.toNat + byteLength chunks ≤ 2131112 ∧
  ∀ j < byteLength chunks, contents (base.toNat + j) = (chunks.flatMap Array.toList)[j]!.toBitVec

private theorem at_segment (r : Routine) (i : Nat) : segment r i =
    (((family keyBase).bytes r).flatMap Array.toList)[i]!.toBitVec := rfl

attribute [local irreducible] segment

private theorem row5 : Present ((family keyBase).address (.multiply (.add (.field .sub))))
    ((family keyBase).bytes (.multiply (.add (.field .sub)))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 103 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2131008 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row4 : Present ((family keyBase).address (.multiply (.add (.field .add))))
    ((family keyBase).bytes (.multiply (.add (.field .add)))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 110 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2130896 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row3 : Present ((family keyBase).address (.multiply (.add (.field .mul))))
    ((family keyBase).bytes (.multiply (.add (.field .mul)))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 973 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2129920 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row11 : Present ((family keyBase).address (.affine (.leaf .power)))
    ((family keyBase).bytes (.affine (.leaf .power))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 266 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2129648 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row10 : Present ((family keyBase).address (.affine .parent))
    ((family keyBase).bytes (.affine .parent)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 149 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2129488 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row6 : Present ((family keyBase).address (.multiply (.double .parent)))
    ((family keyBase).bytes (.multiply (.double .parent))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 808 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2128672 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row2 : Present ((family keyBase).address (.multiply (.add .parent)))
    ((family keyBase).bytes (.multiply (.add .parent))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 1402 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2127264 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row1 : Present ((family keyBase).address (.multiply .main))
    ((family keyBase).bytes (.multiply .main)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 504 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2126752 + j) = _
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

private theorem row0 : Present ((family keyBase).address (.main))
    ((family keyBase).bytes (.main)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 413 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2121728 + j) = _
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

theorem present (r : Routine) : Present ((family keyBase).address r) ((family keyBase).bytes r) := by
  cases r with
  | main => exact row0
  | multiply sub =>
    cases sub with
    | main => exact row1
    | add op =>
      cases op with
      | parent => exact row2
      | field kind => cases kind with
        | mul => exact row3
        | add => exact row4
        | sub => exact row5
    | double op =>
      cases op with
      | parent => exact row6
      | field kind => cases kind with
        | mul => exact row3
        | add => exact row4
        | sub => exact row5
  | affine sub =>
    cases sub with
    | parent => exact row10
    | leaf kind => cases kind with
      | power => exact row11
      | multiply => exact row3

end Discv5.Init.X86_64.Example
