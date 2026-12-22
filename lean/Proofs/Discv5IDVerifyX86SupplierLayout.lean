import Proofs.Discv5IDVerifyX86SupplierFetch

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1
open Crypto.Secp256k1.Verify (operation scalarSite fieldKind)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldImage)
open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.Linked (Family)

def Fits {ι : Type} (base : Val) (f g : Family ι) (j : ι) : Prop :=
  f.address j = base + g.address j ∧ f.bytes j = g.bytes j ∧
  (g.address j).toNat + byteLength (g.bytes j) ≤ 6088

theorem parent_fits (base : Val) (j : Unit) : Fits base (family base) (family 0) j := by
  cases j
  exact ⟨(BitVec.add_zero base).symm, rfl, by decide +kernel⟩

theorem lift_fits (base : Val) (j : LiftX.X86_64.Image) :
    Fits base (LiftX.X86_64.family (liftBase base))
      (LiftX.X86_64.family (liftBase 0)) j := by
  cases j <;> try (rename_i child; cases child)
  all_goals
    constructor
    · simp only [LiftX.X86_64.family, LiftX.X86_64.Image.address, LiftX.X86_64.powerBase,
        LiftX.X86_64.fieldBase, liftBase, BitVec.add_assoc]
      rfl
    · exact ⟨rfl, by decide +kernel⟩

theorem mul_fits (base : Val) (j : PointMul.X86_64.Image) :
    Fits base (PointMul.X86_64.family (base + destination .multiply))
      (PointMul.X86_64.family (0 + destination .multiply)) j := by
  cases j <;> try (rename_i child; cases child)
  all_goals try (rename_i op; cases op)
  all_goals
    constructor
    · simp only [PointMul.X86_64.family, PointMul.X86_64.addBase, PointMul.X86_64.doubleBase, PointAdd.X86_64.family,
        PointDouble.X86_64.family, PointAdd.X86_64.Image.address, PointDouble.X86_64.Image.address, BitVec.add_assoc]
      rfl
    · exact ⟨rfl, by decide +kernel⟩

theorem inverse_fits (base : Val) (j : PointAffine.X86_64.Image) :
    Fits base (PointAffine.X86_64.family (base + destination .affine))
      (PointAffine.X86_64.family (0 + destination .affine)) j := by
  cases j <;> try (rename_i child; cases child)
  all_goals
    constructor
    · simp only [PointAffine.X86_64.family, PointAffine.X86_64.Image.address, PointAffine.X86_64.powerBase,
        PointAffine.X86_64.childFamily, ModPow.X86_64.familyAt, BitVec.add_assoc]
      rfl
    · exact ⟨rfl, by decide +kernel⟩

theorem scalar_fits : ∀ j : Fin 8,
    (destination (operation (scalarSite j))).toNat + byteLength (fieldImage (fieldKind j)) ≤ 6088 := by
  decide +kernel

end Discv5.IDVerify.Supplier.X86_64
