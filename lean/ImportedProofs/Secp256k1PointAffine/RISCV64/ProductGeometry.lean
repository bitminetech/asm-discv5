import ImportedProofs.Secp256k1PointAffine.RISCV64.Active

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets stackRegion_slice)
open Crypto.P256.ModMul.RISCV64 (stackRegion resultRegion leftRegion rightRegion constantRegion Footprints)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)

def productStack (s : CPU) : Region := regionSlice (callStack s) 176 32

def productOutput (s : CPU) (site : ProductSite) : Region :=
  regionSlice (callOutput s) site.coordinate.toNat 32

def productLeft (s : CPU) (site : ProductSite) : Region :=
  if site.isDecode then productOutput s site else regionSlice (callInput s) site.coordinate.toNat 32

def ProductSite.rhsOffset (site : ProductSite) : Nat := if site.isDecode then 240 else 208

def productRight (s : CPU) (site : ProductSite) : Region :=
  regionSlice (callStack s) site.rhsOffset 32

def productTable (s : CPU) : Region := regionSlice (fieldRecord s) 0 40

theorem ProductSite.coordinate_fit (site : ProductSite) : site.coordinate.toNat + 32 ≤ 64 := by
  cases site <;> decide +kernel

theorem ProductSite.coordinate_aligned (site : ProductSite) : site.coordinate.toNat % 8 = 0 := by
  cases site <;> decide +kernel

theorem ProductSite.rhs_fit (site : ProductSite) : site.rhsOffset + 32 ≤ 384 := by
  cases site <;> decide +kernel

theorem ProductSite.rhs_aligned (site : ProductSite) : site.rhsOffset % 8 = 0 := by
  cases site <;> decide +kernel

private theorem stack_area {s : CPU} : s.reg 2 - 176#64 = (callStack s).base + 208#64 := by
  have shape := stackRegion_slice (s.reg 2) 384 208 176 (by decide)
  exact (congrArg Region.base shape).symm

theorem product_stack {s t : CPU} {site : ProductSite} (p : Pointers s t)
    (e : ProductCalled site s.pc t (site.callee t)) :
    stackRegion (site.callee t) = productStack s := by
  change Region.mk ((site.callee t).reg 2 - 32#64) 32 = _
  rw [e.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide), p.sp]
  unfold productStack callStack
  rw [BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem product_output {s t : CPU} {site : ProductSite} (p : Pointers s t)
    (e : ProductCalled site s.pc t (site.callee t)) :
    resultRegion (site.callee t) = productOutput s site := by
  change Region.mk ((site.callee t).reg 10) 32 = _
  rw [e.destination, p.xy]
  cases site <;> rfl

theorem product_left {s t : CPU} {site : ProductSite} (p : Pointers s t)
    (e : ProductCalled site s.pc t (site.callee t)) :
    leftRegion (site.callee t) = productLeft s site := by
  change Region.mk ((site.callee t).reg 11) 32 = _
  rw [e.lhs, p.xy, p.point]
  cases site <;> rfl

theorem product_right {s t : CPU} {site : ProductSite} (p : Pointers s t)
    (e : ProductCalled site s.pc t (site.callee t)) :
    rightRegion (site.callee t) = productRight s site := by
  change Region.mk ((site.callee t).reg 12) 32 = _
  rw [e.rhs, p.sp, stack_area, BitVec.add_assoc]
  cases site <;> rfl

theorem product_table {s t : CPU} {site : ProductSite} (p : Pointers s t)
    (e : ProductCalled site s.pc t (site.callee t)) :
    constantRegion (site.callee t) = productTable s := by
  change Region.mk ((site.callee t).reg 13) 40 = _
  rw [e.table, p.table]
  simp [productTable, regionSlice]

theorem stack_in_parent {s : CPU} (c : WrapperEntry s) : ∀ p, (productStack s).Contains p → (callStack s).Contains p :=
  regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 384; decide)

theorem result_in_parent {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    ∀ p, (productOutput s site).Contains p → (callOutput s).Contains p :=
  regionSlice_inside _ _ _ c.outputRead.extent site.coordinate_fit

theorem table_in_image {s : CPU} (c : WrapperEntry s) : ∀ p, (productTable s).Contains p → (callImage s).Contains p :=
  fun p h => field_inside c p (regionSlice_inside _ _ _ c.field.extent (by change 40 ≤ 72; decide) p h)

theorem right_in_stack {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    ∀ p, (productRight s site).Contains p → (callStack s).Contains p :=
  regionSlice_inside _ _ _ c.stackRead.extent site.rhs_fit

theorem left_in_parent {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    ∀ p, (productLeft s site).Contains p → (callInput s).Contains p ∨ (callOutput s).Contains p := by
  intro p h
  unfold productLeft at h
  split at h
  · exact .inr (result_in_parent c site p h)
  · have fits : site.coordinate.toNat + 32 ≤ (callInput s).bytes := by
      change _ ≤ 96
      have := site.coordinate_fit
      omega
    exact .inl (regionSlice_inside _ _ _ c.input.extent fits p h)

theorem stack_left {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    (productStack s).Disjoint (productLeft s site) := by
  intro p h
  have stack := stack_in_parent c p h.1
  rcases left_in_parent c site p h.2 with pt | out
  · exact c.stackPoint p ⟨stack, pt⟩
  · exact c.stackOutput p ⟨stack, out⟩

theorem stack_right {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    (productStack s).Disjoint (productRight s site) :=
  regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by cases site <;> decide +kernel) site.rhs_fit

theorem stack_result {s : CPU} (c : WrapperEntry s) (site : ProductSite) :
    (productStack s).Disjoint (productOutput s site) :=
  disjoint_subsets c.stackOutput (stack_in_parent c) (result_in_parent c site)

theorem stack_table {s : CPU} (c : WrapperEntry s) :
    (productStack s).Disjoint (productTable s) :=
  disjoint_subsets c.stackCode (stack_in_parent c) (table_in_image c)

theorem product_link_even {s : CPU} (c : WrapperEntry s) (site : ProductSite) : (site.continueAt s.pc).toNat % 2 = 0 := by
  have even := c.codeAligned
  unfold ProductSite.continueAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have branch : (site.branchOffset + 4) % 2 = 0 := by cases site <;> decide +kernel
  omega

end Discv5.Imported.Secp256k1PointAffine.RISCV64
