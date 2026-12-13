import ImportedProofs.Secp256k1PointAffine.X86_64.Sequence

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)

def xValue (s : Cpu) : Nat := (readLimbs s.mem (callInput s).base).value
def yValue (s : Cpu) : Nat := (readLimbs s.mem ((callInput s).base + 32#64)).value

def outputPair (s : Cpu) (m : Mem) : Nat × Nat :=
  ((readLimbs m (callOutput s).base).value, (readLimbs m ((callOutput s).base + 32#64)).value)

private theorem original_coordinate {s t : Cpu} {a : Authority} (common : ProductCommon s t)
    (h : WrapperEntry s a) (off : Nat) (fits : off + 32 ≤ (callInput s).bytes) :
    readLimbs t.mem (regionSlice (callInput s) off 32).base =
      readLimbs s.mem (regionSlice (callInput s) off 32).base :=
  read_limbs_of_agreement s.mem t.mem (regionSlice (callInput s) off 32)
    (regionSlice_valid _ _ _ h.input.extent fits) (by change 32 ≤ 32; decide) fun p hit =>
      common.shared p (.inl (regionSlice_inside _ off 32 h.input.extent fits p hit))

private theorem x_frame {s t : Cpu} {a : Authority} {site : ProductSite}
    (h : WrapperEntry s a) (run : ProductRun s t a site) (y : site.coordinateOffset = 32) :
    readLimbs (site.out t).mem (callOutput s).base = readLimbs t.mem (callOutput s).base := by
  have fits : 32 + 32 ≤ (callOutput s).bytes := by change 64 ≤ 64; decide
  have valid := regionSlice_valid _ 0 32 h.outputRead.extent (by change 32 ≤ 64; decide)
  have same := read_limbs_of_agreement t.mem (site.out t).mem (ProductSite.xDecode.output s) valid
    (by change 32 ≤ 32; decide) fun p x => run.frame p
      (fun scratch => h.stackOutput p ⟨regionSlice_inside _ 128 56 h.stackRead.extent
        (by change 184 ≤ 304; decide) p scratch, ProductSite.xDecode.output_inside h p x⟩)
      (fun out => regionSlices_disjoint _ 0 32 32 32 h.outputRead.extent (by decide) fits p
        ⟨x, by simpa only [ProductSite.output, y] using out⟩)
  simpa [ProductSite.output, ProductSite.coordinateOffset, regionSlice] using same

attribute [local irreducible] ProductSite.out afterPower

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in

theorem ProductSequence.coordinates {s : Cpu} {a : Authority} {h : WrapperEntry s a}
    {permissions : ScopedAuthority (scope s) a} {t : Cpu} (sequence : ProductSequence h permissions t) :
    outputPair s (afterYDecode t).mem = affine (xValue s) (yValue s) (zValue s) := by
  have initial : ProductCommon s t := sequence.start ▸ (h.power_run permissions).common
  have afterXP : ProductCommon s (afterXProduct t) := sequence.xProduct.common initial h
  have afterXD : ProductCommon s (afterXDecode t) := sequence.xDecode.common afterXP h
  have afterYP : ProductCommon s (afterYProduct t) := sequence.yProduct.common afterXD h
  have xp := sequence.xProduct.value
  have xd := sequence.xDecode.value
  have yp := sequence.yProduct.value
  have yd := sequence.yDecode.value
  have xEq : (readLimbs t.mem (ProductSite.xProduct.left s).base).value = xValue s := by
    have w := original_coordinate initial h 0 (by change 32 ≤ 96; decide)
    simpa [xValue, ProductSite.left, ProductSite.isDecode, ProductSite.coordinateOffset, regionSlice] using
      congrArg Crypto.P256.ModAdd.Words.value w
  have yEq : (readLimbs (afterXDecode t).mem (ProductSite.yProduct.left s).base).value = yValue s :=
    congrArg Crypto.P256.ModAdd.Words.value (original_coordinate afterXD h 32 (by change 64 ≤ 96; decide))
  have xProductBase : (ProductSite.xProduct.output s).base = (callOutput s).base :=
    BitVec.add_zero _
  have xDecodeBase : (ProductSite.xDecode.output s).base = (callOutput s).base :=
    BitVec.add_zero _
  have xDecodeLeft : (ProductSite.xDecode.left s).base = (callOutput s).base :=
    BitVec.add_zero _
  have yProductBase : (ProductSite.yProduct.output s).base = (callOutput s).base + 32#64 := rfl
  have yDecodeBase : (ProductSite.yDecode.output s).base = (callOutput s).base + 32#64 := rfl
  have yDecodeLeft : (ProductSite.yDecode.left s).base = (callOutput s).base + 32#64 := rfl
  rw [xProductBase, xEq,
    show ProductSite.xProduct.right s = inverseRegion s from rfl, initial.inverse] at xp
  change (readLimbs (afterXProduct t).mem (callOutput s).base).value = _ at xp
  rw [xDecodeBase, xDecodeLeft, xp,
    show ProductSite.xDecode.right s = oneRegion s from rfl, afterXP.one] at xd
  rw [yProductBase, yEq,
    show ProductSite.yProduct.right s = inverseRegion s from rfl, afterXD.inverse] at yp
  change (readLimbs (afterYProduct t).mem ((callOutput s).base + 32#64)).value = _ at yp
  rw [yDecodeBase, yDecodeLeft, yp,
    show ProductSite.yDecode.right s = oneRegion s from rfl, afterYP.one] at yd
  have keepY1 := x_frame h sequence.yProduct (by decide)
  have keepY2 := x_frame h sequence.yDecode (by decide)
  change readLimbs (afterYProduct t).mem (callOutput s).base =
    readLimbs (afterXDecode t).mem (callOutput s).base at keepY1
  change readLimbs (afterYDecode t).mem (callOutput s).base =
    readLimbs (afterYProduct t).mem (callOutput s).base at keepY2
  change (readLimbs (afterXDecode t).mem (callOutput s).base).value = _ at xd
  change (readLimbs (afterYDecode t).mem ((callOutput s).base + 32#64)).value = _ at yd
  unfold outputPair affine
  rw [keepY2, keepY1, xd, yd]
  exact congrArg₂ Prod.mk (multiply_then_decode _ _ h.xReduced) (multiply_then_decode _ _ h.yReduced)

end Discv5.Imported.Secp256k1PointAffine.X86_64
