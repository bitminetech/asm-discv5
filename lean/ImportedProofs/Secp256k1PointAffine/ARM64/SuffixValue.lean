import ImportedProofs.Secp256k1PointAffine.ARM64.Coordinates
import ImportedProofs.Secp256k1PointAffine.ARM64.Flow
import ImportedProofs.Secp256k1PointAffine.ARM64.Exit

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure OutputGeometry (s : Arm64.State) : Prop where
  valid : ∀ slot : CoordinateSlot, (slot.region s).Valid
  distinct : ∀ site : ProductSite, ∀ slot : CoordinateSlot, slot ≠ site.destinationSlot →
    (site.destinationSlot.region s).Disjoint (slot.region s)

attribute [local irreducible] ProductSite.result

theorem ProductSite.result_region (site : ProductSite) (s : Arm64.State) (slot : CoordinateSlot) :
    slot.region (site.result s) = slot.region s := by
  unfold CoordinateSlot.region
  rw [site.result_layout]

theorem OutputGeometry.advance {s : Arm64.State} (h : OutputGeometry s) (site : ProductSite) :
    OutputGeometry (site.result s) := by
  constructor
  · intro slot
    rw [site.result_region]
    exact h.valid slot
  · intro origin slot apart
    rw [site.result_region, site.result_region]
    exact h.distinct origin slot apart

theorem OutputGeometry.kept {s : Arm64.State} (h : OutputGeometry s) (site : ProductSite)
    (operands : Crypto.P256.ModMul.ARM64.Operands (site.callee s))
    (slot : CoordinateSlot) (away : slot ≠ site.destinationSlot) :
    slot.value (site.result s) = slot.value s :=
  site.slot_kept s operands slot (h.valid site.destinationSlot) (h.valid slot) (h.distinct site slot away)

theorem x_suffix_value (s : Arm64.State) (geom : OutputGeometry s) (grants : SuffixGrants s) :
    CoordinateSlot.outputX.value (exitEntry s) =
      Crypto.P256.ModMul.referenceValue (CoordinateSlot.modulus.value s)
        (Crypto.P256.ModMul.referenceValue (CoordinateSlot.modulus.value s)
          (CoordinateSlot.inputX.value s) (CoordinateSlot.inverse.value s)) (CoordinateSlot.one.value s) := by
  have g1 := geom.advance .xProduct
  have g2 := g1.advance .xDecode
  have g3 := g2.advance .yProduct
  have last := g3.kept .yDecode grants.yDecode .outputX (by decide)
  have secondLast := g2.kept .yProduct grants.yProduct .outputX (by decide)
  have decode := ProductSite.xDecode.slot_written (xDecodeEntry s) grants.xDecode
  have first := ProductSite.xProduct.slot_written s grants.xProduct
  simp only [ProductSite.destinationSlot, ProductSite.leftSlot, ProductSite.rightSlot] at decode first
  have m1 := geom.kept .xProduct grants.xProduct .modulus (by decide)
  have one1 := geom.kept .xProduct grants.xProduct .one (by decide)
  change CoordinateSlot.outputX.value (exitEntry s) = _
  calc
    _ = CoordinateSlot.outputX.value (yDecodeEntry s) := last
    _ = CoordinateSlot.outputX.value (yProductEntry s) := secondLast
    _ = _ := by
      change CoordinateSlot.outputX.value (ProductSite.xDecode.result (xDecodeEntry s)) = _
      rw [decode]
      rw [show CoordinateSlot.modulus.value (xDecodeEntry s) = _ from m1,
        show CoordinateSlot.one.value (xDecodeEntry s) = _ from one1, xDecodeEntry, first]

theorem y_suffix_value (s : Arm64.State) (geom : OutputGeometry s) (grants : SuffixGrants s) :
    CoordinateSlot.outputY.value (exitEntry s) =
      Crypto.P256.ModMul.referenceValue (CoordinateSlot.modulus.value s)
        (Crypto.P256.ModMul.referenceValue (CoordinateSlot.modulus.value s)
          (CoordinateSlot.inputY.value s) (CoordinateSlot.inverse.value s)) (CoordinateSlot.one.value s) := by
  have g1 := geom.advance .xProduct
  have g2 := g1.advance .xDecode
  have m1 := geom.kept .xProduct grants.xProduct .modulus (by decide)
  have m2 := g1.kept .xDecode grants.xDecode .modulus (by decide)
  have m3 := g2.kept .yProduct grants.yProduct .modulus (by decide)
  have i1 := geom.kept .xProduct grants.xProduct .inputY (by decide)
  have i2 := g1.kept .xDecode grants.xDecode .inputY (by decide)
  have z1 := geom.kept .xProduct grants.xProduct .inverse (by decide)
  have z2 := g1.kept .xDecode grants.xDecode .inverse (by decide)
  have one1 := geom.kept .xProduct grants.xProduct .one (by decide)
  have one2 := g1.kept .xDecode grants.xDecode .one (by decide)
  have one3 := g2.kept .yProduct grants.yProduct .one (by decide)
  have product := ProductSite.yProduct.slot_written (yProductEntry s) grants.yProduct
  have decode := ProductSite.yDecode.slot_written (yDecodeEntry s) grants.yDecode
  simp only [ProductSite.destinationSlot, ProductSite.leftSlot, ProductSite.rightSlot] at decode product
  have m : CoordinateSlot.modulus.value (yProductEntry s) = CoordinateSlot.modulus.value s := m2.trans m1
  have my : CoordinateSlot.modulus.value (yDecodeEntry s) = CoordinateSlot.modulus.value s := m3.trans m
  have one : CoordinateSlot.one.value (yDecodeEntry s) = CoordinateSlot.one.value s := one3.trans (one2.trans one1)
  have input : CoordinateSlot.inputY.value (yProductEntry s) = CoordinateSlot.inputY.value s := i2.trans i1
  have inverse : CoordinateSlot.inverse.value (yProductEntry s) = CoordinateSlot.inverse.value s := z2.trans z1
  change CoordinateSlot.outputY.value (ProductSite.yDecode.result (yDecodeEntry s)) = _
  rw [decode]
  rw [my, one, yDecodeEntry, product]
  rw [m, input, inverse]

theorem suffix_result_layout (slot : CoordinateSlot) (s : Arm64.State) :
    slot.address (exitEntry s) = slot.address s := by
  rw [exitEntry, ProductSite.result_layout, yDecodeEntry, ProductSite.result_layout,
    yProductEntry, ProductSite.result_layout, xDecodeEntry, ProductSite.result_layout]

theorem suffix_equals_affine (s : Arm64.State) (geom : OutputGeometry s) (grants : SuffixGrants s)
    (returnGrants : ExitGrants (exitEntry s)) (x y z : Nat)
    (xValue : CoordinateSlot.inputX.value s = x) (yValue : CoordinateSlot.inputY.value s = y)
    (xReduced : x < prime) (yReduced : y < prime)
    (inv : CoordinateSlot.inverse.value s = Crypto.P256.ModPow.referenceValue prime z inverseExponent)
    (md : CoordinateSlot.modulus.value s = prime) (one : CoordinateSlot.one.value s = 1) :
    let mem := (runDecoded exit (exitEntry s)).mem
    ((readLimbs mem (CoordinateSlot.outputX.address s)).value,
      (readLimbs mem (CoordinateSlot.outputY.address s)).value) = affine x y z := by
  have xCoordinate := x_suffix_value s geom grants
  rw [xValue, md, inv, one, multiply_then_decode x z xReduced] at xCoordinate
  have yCoordinate := y_suffix_value s geom grants
  rw [yValue, md, inv, one, multiply_then_decode y z yReduced] at yCoordinate
  have unchanged := (exit_effect (exitEntry s) returnGrants).memory
  have xOutput : (readLimbs (runDecoded exit (exitEntry s)).mem
      (CoordinateSlot.outputX.address s)).value = affineCoordinate x z := by
    rw [unchanged, ← suffix_result_layout .outputX s]
    exact xCoordinate
  have yOutput : (readLimbs (runDecoded exit (exitEntry s)).mem
      (CoordinateSlot.outputY.address s)).value = affineCoordinate y z := by
    rw [unchanged, ← suffix_result_layout .outputY s]
    exact yCoordinate
  exact Prod.ext xOutput yOutput

end Discv5.Imported.Secp256k1PointAffine.ARM64
