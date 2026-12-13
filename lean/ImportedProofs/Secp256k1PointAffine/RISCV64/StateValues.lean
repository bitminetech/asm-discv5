import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerLocals

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

theorem product_skips_point {s t u : CPU} {site : ProductSite} (c : WrapperEntry s)
    (result : ProductReturned site s t u) (p : Addr) (inPoint : (callInput s).Contains p) :
    u.mem.cells p = t.mem.cells p :=
  result.frame p (fun h => c.stackPoint p ⟨stack_in_parent c p h, inPoint⟩)
    (fun h => c.outputPoint p ⟨result_in_parent c site p h, inPoint⟩)

theorem product_skips_image {s t u : CPU} {site : ProductSite} (c : WrapperEntry s)
    (result : ProductReturned site s t u) (p : Addr) (inImage : (callImage s).Contains p) :
    u.mem.cells p = t.mem.cells p :=
  result.frame p (fun h => c.stackCode p ⟨stack_in_parent c p h, inImage⟩)
    (fun h => c.outputCode p ⟨result_in_parent c site p h, inImage⟩)

theorem product_skips_locals {s t u : CPU} {site : ProductSite} (c : WrapperEntry s)
    (result : ProductReturned site s t u) (off size : Nat) (afterStack : 208 ≤ off)
    (fits : off + size ≤ 384) (p : Addr) (inside : (regionSlice (callStack s) off size).Contains p) :
    u.mem.cells p = t.mem.cells p :=
  result.frame p (fun h => regionSlices_disjoint _ _ _ _ _ c.stackRead.extent afterStack
      (by exact fits) p ⟨h, inside⟩)
    (fun h => c.stackOutput p ⟨regionSlice_inside _ _ _ c.stackRead.extent (by exact fits) p inside,
      result_in_parent c site p h⟩)

theorem product_right_eq (s : CPU) (site : ProductSite) :
    productRight s site = if site.isDecode then localOne s else localInverse s := by
  cases site <;> rfl

def inputWord (s : CPU) (site : ProductSite) : Region :=
  regionSlice (callInput s) site.coordinate.toNat 32

theorem input_word_valid {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    (inputWord s site).Valid :=
  regionSlice_valid _ _ _ c.input.extent (by change _ ≤ 96; have := site.coordinate_fit; omega)

theorem input_word_inside {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    ∀ p, (inputWord s site).Contains p → (callInput s).Contains p :=
  regionSlice_inside _ _ _ c.input.extent (by change _ ≤ 96; have := site.coordinate_fit; omega)

def zValue (s : CPU) : Nat := (readLimbs s.mem ((callInput s).base + 64#64)).value
def inverseValue (s : CPU) : Nat := Crypto.P256.ModPow.referenceValue prime (zValue s) inverseExponent

structure Persistent (s t : CPU) : Prop where
  source : ∀ p, (callInput s).Contains p → t.mem.cells p = s.mem.cells p
  image : ∀ p, (callImage s).Contains p → t.mem.cells p = s.mem.cells p
  inverse : (readLimbs t.mem (localInverse s).base).value = inverseValue s
  one : (readLimbs t.mem (localOne s).base).value = 1
  saved : ∀ p, (localSaved s).Contains p → t.mem.cells p = (powerEntry s).mem.cells p

theorem Persistent.power {s t : CPU} (c : WrapperEntry s) (result : PowerReturned s t) :
    Persistent s t :=
  ⟨fun p hit => power_outside_original c result p (fun h => c.stackPoint p ⟨h, hit⟩),
    fun p hit => power_outside_original c result p (fun h => c.stackCode p ⟨h, hit⟩),
    power_inverse_value result, power_one_value c result,
    power_preserves_local c result 272 104 (by decide) (by decide)⟩

theorem Persistent.product {s t u : CPU} {site : ProductSite} (c : WrapperEntry s)
    (prior : Persistent s t) (result : ProductReturned site s t u) : Persistent s u := by
  have invValid : (localInverse s).Valid := regionSlice_valid _ _ _ c.stackRead.extent (by change 240 ≤ 384; decide)
  have oneValid : (localOne s).Valid := regionSlice_valid _ _ _ c.stackRead.extent (by change 272 ≤ 384; decide)
  refine ⟨fun p h => (product_skips_point c result p h).trans (prior.source p h),
    fun p h => (product_skips_image c result p h).trans (prior.image p h), ?_, ?_,
    fun p h => (product_skips_locals c result 272 104 (by decide) (by decide) p h).trans (prior.saved p h)⟩
  · rw [limbs_region rfl invValid (product_skips_locals c result 208 32 (by decide) (by decide)), prior.inverse]
  · rw [limbs_region rfl oneValid (product_skips_locals c result 240 32 (by decide) (by decide)), prior.one]

theorem Persistent.point_value {s t : CPU} (c : WrapperEntry s) (data : Persistent s t) (site : ProductSite) :
    readLimbs t.mem (inputWord s site).base = readLimbs s.mem (inputWord s site).base :=
  limbs_region rfl (input_word_valid c site) (fun p h => data.source p (input_word_inside c site p h))

theorem Persistent.modulus {s t : CPU} (c : WrapperEntry s) (data : Persistent s t) :
    (readLimbs t.mem (productTable s).base).value = prime := by
  let r := regionSlice (fieldRecord s) 0 32
  have valid : r.Valid := regionSlice_valid _ _ _ c.field.extent (by change 32 ≤ 72; decide)
  have same := limbs_region (r := r) rfl valid (fun p h =>
    data.image p (field_inside c p (regionSlice_inside _ _ _ c.field.extent (by change 32 ≤ 72; decide) p h)))
  have atBase : r.base = (fieldRecord s).base := by simp [r, regionSlice]
  unfold productTable
  simp only [regionSlice, BitVec.add_zero]
  rw [atBase] at same
  rw [same, c.fieldValue]

theorem Persistent.n0 {s t : CPU} (c : WrapperEntry s) (data : Persistent s t) :
    (t.mem.read64 ((productTable s).base + 32#64)).toNat = 0xd838091dd2253531 := by
  have same : t.mem.read64 ((fieldRecord s).base + 32#64) = s.mem.read64 ((fieldRecord s).base + 32#64) := by
    apply read64_agree
    intro i hi
    apply data.image
    apply field_inside c
    rw [← show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.field.extent _ (by change 32 + i < 72; omega)
  simp only [productTable, regionSlice, BitVec.add_zero]
  rw [same, c.n0Value]

theorem Persistent.right_value {s t : CPU} (data : Persistent s t) (site : ProductSite) :
    (readLimbs t.mem (productRight s site).base).value = if site.isDecode then 1 else inverseValue s := by
  rw [product_right_eq]
  split
  · exact data.one
  · exact data.inverse

theorem Persistent.operands {s t : CPU} (c : WrapperEntry s) (data : Persistent s t) (site : ProductSite)
    (lhs : (readLimbs t.mem (productLeft s site).base).value < prime) : ProductOperands site s t := by
  refine ⟨Persistent.modulus c data, Persistent.n0 c data, lhs, ?_⟩
  rw [data.right_value site]
  split
  · decide +kernel
  · exact inverse_result_reduced _

theorem input_reduced {s t : CPU} (c : WrapperEntry s) (data : Persistent s t) (site : ProductSite) :
    (readLimbs t.mem (inputWord s site).base).value < prime := by
  rw [Persistent.point_value c data site]
  cases site
  · simpa [inputWord, ProductSite.coordinate, regionSlice] using c.xReduced
  · simpa [inputWord, ProductSite.coordinate, regionSlice] using c.xReduced
  · exact c.yReduced
  · exact c.yReduced

end Discv5.Imported.Secp256k1PointAffine.RISCV64
