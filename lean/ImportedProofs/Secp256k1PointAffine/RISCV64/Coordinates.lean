import ImportedProofs.Secp256k1PointAffine.RISCV64.StateValues

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul (referenceValue)

structure AffineState (s t : CPU) : Prop where
  pointers : Pointers s t
  memory : NativeMemory s t
  values : Persistent s t
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  frame : ∀ p, ¬(callStack s).Contains p → ¬(callOutput s).Contains p → t.mem.cells p = s.mem.cells p

theorem AffineState.after_product {s t u : CPU} {site : ProductSite} {events : List (List Access)}
    (c : WrapperEntry s) (old : AffineState s t) (path : Replay (familyAt s.pc) t events u)
    (result : ProductReturned site s t u) : AffineState s u := by
  refine ⟨result.pointers, NativeMemory.after c old.memory path, Persistent.product c old.values result,
    fun r kept => (result.globals r kept).trans (old.globals r kept), ?_⟩
  intro p noStack noOut
  exact (result.frame p (fun hit => noStack (stack_in_parent c p hit))
    (fun hit => noOut (result_in_parent c site p hit))).trans (old.frame p noStack noOut)

def xValue (s : CPU) : Nat := (readLimbs s.mem (inputWord s .xProduct).base).value
def yValue (s : CPU) : Nat := (readLimbs s.mem (inputWord s .yProduct).base).value

def xAddress (s : CPU) : Addr := (productOutput s .xProduct).base
def yAddress (s : CPU) : Addr := (productOutput s .yProduct).base

private theorem x_val_bound {s : CPU} (c : WrapperEntry s) : xValue s < prime := by
  simpa [xValue, inputWord, ProductSite.coordinate, regionSlice] using c.xReduced

private theorem y_val_bound {s : CPU} (c : WrapperEntry s) : yValue s < prime := c.yReduced

private theorem run_scaled {s t : CPU} (c : WrapperEntry s) (a : AffineState s t)
    (site : ProductSite) (pc : t.pc = s.pc + BitVec.ofNat 64 site.startOffset) (scaled : site.isDecode = false) :
    ∃ out, Replay (familyAt s.pc) t (site.trace t) out ∧ AffineState s out ∧
      out.pc = site.continueAt s.pc ∧
      (readLimbs out.mem (productOutput s site).base).value =
        referenceValue prime (readLimbs s.mem (inputWord s site).base).value (inverseValue s) ∧
      ProductReturned site s t out := by
  have left : productLeft s site = inputWord s site := by simp [productLeft, scaled, inputWord]
  have bounded : (readLimbs t.mem (productLeft s site).base).value < prime := by
    rw [left]
    exact input_reduced c a.values site
  have spec := Persistent.operands c a.values site bounded
  obtain ⟨out, run, result⟩ := product_effect c site a.pointers a.memory pc spec
  refine ⟨out, run, AffineState.after_product c a run result, result.pc, ?_, result⟩
  have lhs := congrArg Crypto.P256.ModAdd.Words.value (Persistent.point_value c a.values site)
  have lhs' : (readLimbs t.mem (productLeft s site).base).value =
      (readLimbs s.mem (inputWord s site).base).value :=
    (congrArg (fun r : Region => (readLimbs t.mem r.base).value) left).trans lhs
  have rhs : (readLimbs t.mem (productRight s site).base).value = inverseValue s :=
    (a.values.right_value site).trans (if_neg (fun yes => Bool.false_ne_true (scaled.symm.trans yes)))
  exact result.value.trans (congrArg₂ (referenceValue prime) lhs' rhs)

theorem run_xProduct {s t : CPU} (c : WrapperEntry s) (a : AffineState s t) (pc : t.pc = s.pc + 0x46#64) :
    ∃ out, Replay (familyAt s.pc) t (ProductSite.xProduct.trace t) out ∧ AffineState s out ∧
      out.pc = s.pc + 0x52#64 ∧
      (readLimbs out.mem (xAddress s)).value = referenceValue prime (xValue s) (inverseValue s) := by
  obtain ⟨out, run, active, next, value, _⟩ := run_scaled c a .xProduct pc rfl
  exact ⟨out, run, active, next, value⟩

theorem run_xDecode {s t : CPU} (c : WrapperEntry s) (a : AffineState s t) (pc : t.pc = s.pc + 0x52#64)
    (scaled : (readLimbs t.mem (xAddress s)).value = referenceValue prime (xValue s) (inverseValue s)) :
    ∃ out, Replay (familyAt s.pc) t (ProductSite.xDecode.trace t) out ∧ AffineState s out ∧
      out.pc = s.pc + 0x5e#64 ∧ (readLimbs out.mem (xAddress s)).value = affineCoordinate (xValue s) (zValue s) := by
  have lhs : (readLimbs t.mem (productLeft s .xDecode).base).value < prime := by
    change (readLimbs t.mem (xAddress s)).value < prime
    rw [scaled]
    exact Crypto.P256.ModPow.RISCV64.ref_bound _ _ _ prime_pos
  have spec := Persistent.operands c a.values .xDecode lhs
  obtain ⟨out, run, result⟩ := product_effect c .xDecode a.pointers a.memory pc spec
  refine ⟨out, run, AffineState.after_product c a run result, result.pc, ?_⟩
  have v := result.value
  change (readLimbs out.mem (xAddress s)).value = referenceValue prime
    (readLimbs t.mem (xAddress s)).value (readLimbs t.mem (productRight s .xDecode).base).value at v
  rw [scaled, a.values.right_value .xDecode] at v
  exact v.trans (multiply_then_decode _ _ (x_val_bound c))

private theorem x_survives_y {s t u : CPU} {site : ProductSite} (c : WrapperEntry s)
    (result : ProductReturned site s t u) (atY : site.coordinate.toNat = 32) :
    readLimbs u.mem (xAddress s) = readLimbs t.mem (xAddress s) := by
  let target := productOutput s .xProduct
  have valid : target.Valid := regionSlice_valid _ 0 32 c.outputRead.extent (by change 32 ≤ 64; decide)
  apply limbs_region (r := target) rfl valid
  intro p hit
  apply result.frame p
  · intro stack
    exact c.stackOutput p ⟨stack_in_parent c p stack, result_in_parent c .xProduct p hit⟩
  · intro y
    unfold productOutput at y
    rw [atY] at y
    exact regionSlices_disjoint _ 0 32 32 32 c.outputRead.extent (by decide)
      (by change 64 ≤ 64; decide) p ⟨hit, y⟩

theorem run_yProduct {s t : CPU} (c : WrapperEntry s) (a : AffineState s t) (pc : t.pc = s.pc + 0x5e#64) :
    ∃ out, Replay (familyAt s.pc) t (ProductSite.yProduct.trace t) out ∧ AffineState s out ∧
      out.pc = s.pc + 0x6e#64 ∧
      (readLimbs out.mem (yAddress s)).value = referenceValue prime (yValue s) (inverseValue s) ∧
      readLimbs out.mem (xAddress s) = readLimbs t.mem (xAddress s) := by
  obtain ⟨out, run, active, next, value, result⟩ := run_scaled c a .yProduct pc rfl
  exact ⟨out, run, active, next, value, x_survives_y c result rfl⟩

theorem run_yDecode {s t : CPU} (c : WrapperEntry s) (a : AffineState s t) (pc : t.pc = s.pc + 0x6e#64)
    (scaled : (readLimbs t.mem (yAddress s)).value = referenceValue prime (yValue s) (inverseValue s)) :
    ∃ out, Replay (familyAt s.pc) t (ProductSite.yDecode.trace t) out ∧ AffineState s out ∧
      out.pc = s.pc + 0x7e#64 ∧ (readLimbs out.mem (yAddress s)).value = affineCoordinate (yValue s) (zValue s) ∧
      readLimbs out.mem (xAddress s) = readLimbs t.mem (xAddress s) := by
  have lhs : (readLimbs t.mem (productLeft s .yDecode).base).value < prime := by
    change (readLimbs t.mem (yAddress s)).value < prime
    rw [scaled]
    exact Crypto.P256.ModPow.RISCV64.ref_bound _ _ _ prime_pos
  have spec := Persistent.operands c a.values .yDecode lhs
  obtain ⟨out, run, result⟩ := product_effect c .yDecode a.pointers a.memory pc spec
  refine ⟨out, run, AffineState.after_product c a run result, result.pc, ?_, x_survives_y c result rfl⟩
  have v := result.value
  change (readLimbs out.mem (yAddress s)).value = referenceValue prime
    (readLimbs t.mem (yAddress s)).value (readLimbs t.mem (productRight s .yDecode).base).value at v
  rw [scaled, a.values.right_value .yDecode] at v
  exact v.trans (multiply_then_decode _ _ (y_val_bound c))

end Discv5.Imported.Secp256k1PointAffine.RISCV64
