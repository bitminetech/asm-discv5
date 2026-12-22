import ImportedProofs.Secp256k1Sign.InitBadMemoryRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Crypto.Keccak256 (byteLength)

def Present (base : Addr) (chunks : List (Array UInt8)) : Prop :=
  2120944 ≤ base.toNat ∧ base.toNat + byteLength chunks + 2 ≤ 2132504 ∧
  ∀ j < byteLength chunks, contents (base.toNat + j) = (chunks.flatMap Array.toList)[j]!.toBitVec

private theorem at_segment (r : Image) (i : Nat) : segment r i =
    (((imagesAt keyBase).bytes r).flatMap Array.toList)[i]!.toBitVec := rfl

attribute [local irreducible] segment

private theorem row5 : Present ((imagesAt keyBase).address (.multiply (.add (.field .sub))))
    ((imagesAt keyBase).bytes (.multiply (.add (.field .sub)))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 198 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2132304 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row4 : Present ((imagesAt keyBase).address (.multiply (.add (.field .add))))
    ((imagesAt keyBase).bytes (.multiply (.add (.field .add)))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 236 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2132064 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row3 : Present ((imagesAt keyBase).address (.multiply (.add (.field .mul))))
    ((imagesAt keyBase).bytes (.multiply (.add (.field .mul)))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 1164 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2130896 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row11 : Present ((imagesAt keyBase).address (.affine (.leaf .power)))
    ((imagesAt keyBase).bytes (.affine (.leaf .power))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 212 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2130672 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row10 : Present ((imagesAt keyBase).address (.affine .wrapper))
    ((imagesAt keyBase).bytes (.affine .wrapper)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 116 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2130544 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row6 : Present ((imagesAt keyBase).address (.multiply (.double .parent)))
    ((imagesAt keyBase).bytes (.multiply (.double .parent))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 436 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2130096 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row2 : Present ((imagesAt keyBase).address (.multiply (.add .parent)))
    ((imagesAt keyBase).bytes (.multiply (.add .parent))) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 712 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2129376 + j) = _
  unfold contents
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

private theorem row1 : Present ((imagesAt keyBase).address (.multiply .main))
    ((imagesAt keyBase).bytes (.multiply .main)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 344 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2129024 + j) = _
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

private theorem row0 : Present ((imagesAt keyBase).address (.main))
    ((imagesAt keyBase).bytes (.main)) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro j hj
  change j < 852 at hj
  refine Eq.trans ?_ (at_segment _ j)
  change contents (2120944 + j) = _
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

theorem present (r : Image) : Present ((imagesAt keyBase).address r) ((imagesAt keyBase).bytes r) := by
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
    | wrapper => exact row10
    | leaf kind => cases kind with
      | power => exact row11
      | multiply => exact row3

end Discv5.Init.RISCV64.Example
