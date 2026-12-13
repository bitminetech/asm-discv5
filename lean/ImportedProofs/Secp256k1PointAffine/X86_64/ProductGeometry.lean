import ImportedProofs.Secp256k1PointAffine.X86_64.ProductEffect

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.ModMul.X86_64 (CallGrants stackRegion resultRegion)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

def ProductSite.coordinateOffset : ProductSite → Nat
  | .xProduct | .xDecode => 0
  | .yProduct | .yDecode => 32

def ProductSite.rightOffset (site : ProductSite) : Nat := if site.isDecode then 216 else 184

def productScratch (s : Cpu) : Region := regionSlice (callStack s) 128 56

structure ProductContext (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  xy : t.regs.get .rbx = s.regs.get .rdi
  point : t.regs.get .rbp = s.regs.get .rsi
  modulus : t.regs.get .r15 = s.rip + 0x628#64
  live : t.ms = none

theorem PowerReturned.context {s t : Cpu} (h : PowerReturned s t) : ProductContext s t :=
  ⟨h.stack, h.xy, h.point, h.table, h.live⟩

theorem ProductReturned.context {site : ProductSite} {base : Val} {s t out : Cpu}
    (h : ProductReturned site base t out) (prior : ProductContext s t) : ProductContext s out :=
  ⟨h.stack.trans prior.stack, (h.saved 0).trans prior.xy, (h.saved 1).trans prior.point,
    (h.saved 5).trans prior.modulus, h.live⟩

attribute [local irreducible] ProductSite.callee

theorem ProductCalled.stack_region {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    stackRegion (site.callee t) = productScratch s := by
  unfold stackRegion savedBase productScratch callStack
  rw [called.stack, ctx.stack, BitVec.sub_sub, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem ProductCalled.result_region {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    resultRegion (site.callee t) = regionSlice (callOutput s) site.coordinateOffset 32 := by
  unfold resultRegion
  rw [called.destination, ctx.xy]
  cases site <;> rfl

theorem ProductCalled.left_region {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    ((⟨(site.callee t).regs.get .rsi, 32⟩ : Region)) =
      regionSlice (if site.isDecode then callOutput s else callInput s) site.coordinateOffset 32 := by
  rw [called.lhs, ctx.xy, ctx.point]
  cases site <;> rfl

theorem ProductCalled.right_region {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    ((⟨(site.callee t).regs.get .rdx, 32⟩ : Region)) = regionSlice (callStack s) site.rightOffset 32 := by
  rw [called.rhs, ctx.stack]
  unfold callStack
  rw [stackRegion_slice _ _ _ _ (by cases site <;> decide)]
  cases site <;> simp [ProductSite.isDecode, ProductSite.rightOffset] <;> bv_omega

theorem ProductCalled.table_region {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    ((⟨(site.callee t).regs.get .rcx, 40⟩ : Region)) = regionSlice (fieldRecord s) 0 40 := by
  rw [called.table, ctx.modulus]
  simp [regionSlice, fieldRecord, callImage, modulusOffset]

theorem ProductCalled.link_region {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    ((⟨(site.callee t).regs.get .rsp, 8⟩ : Region)) = regionSlice (callStack s) 176 8 := by
  rw [called.stack, ctx.stack, BitVec.sub_sub, callStack, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem WrapperEntry.product_apart {s t : Cpu} {a : Authority} (h : WrapperEntry s a)
    {site : ProductSite} (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    (stackRegion (site.callee t)).Valid ∧ (resultRegion (site.callee t)).Valid ∧
      (stackRegion (site.callee t)).Disjoint (resultRegion (site.callee t)) := by
  rw [called.stack_region ctx, called.result_region ctx]
  have fitness : site.coordinateOffset + 32 ≤ (callOutput s).bytes := by
    change site.coordinateOffset + 32 ≤ 64
    cases site <;> decide
  have scratch : 128 + 56 ≤ (callStack s).bytes := by change 184 ≤ 304; decide
  exact ⟨regionSlice_valid _ _ _ h.stackRead.extent scratch,
    regionSlice_valid _ _ _ h.outputWrite.extent fitness,
    disjoint_subsets h.stackOutput (regionSlice_inside _ _ _ h.stackRead.extent scratch)
      (regionSlice_inside _ _ _ h.outputWrite.extent fitness)⟩

private theorem scratch_base {site : ProductSite} {s t : Cpu}
    (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    savedBase (site.callee t) = (regionSlice (callStack s) 128 48).base :=
  congrArg Region.base (called.stack_region ctx)

theorem WrapperEntry.product_grants {s t : Cpu} {a : Authority} (h : WrapperEntry s a)
    {site : ProductSite} (called : ProductCalled site s.rip t (site.callee t)) (ctx : ProductContext s t) :
    CallGrants a (site.callee t) := by
  have leftFits : site.coordinateOffset + 32 ≤ (if site.isDecode then callOutput s else callInput s).bytes := by
    cases site <;> first | change 32 ≤ 96; decide | change 32 ≤ 64; decide |
      change 64 ≤ 96; decide | change 64 ≤ 64; decide
  have leftOriginal : Crypto.P256.ModPow.X86_64.Readable
      (if site.isDecode then callOutput s else callInput s) a := by
    cases site <;> first | exact h.input | exact h.outputRead
  have left := Readable.slice leftOriginal _ _ leftFits
  have right := Readable.slice h.stackRead site.rightOffset 32
    (by change site.rightOffset + 32 ≤ 304; cases site <;> decide)
  have table := Readable.slice h.field 0 40 (by change 40 ≤ 72; decide)
  have dest := Writable.slice h.outputWrite site.coordinateOffset 32
    (by change site.coordinateOffset + 32 ≤ 64; cases site <;> decide)
  have savedRead := Readable.slice h.stackRead 128 48 (by change 176 ≤ 304; decide)
  have savedWrite := Writable.slice h.stackWrite 128 48 (by change 176 ≤ 304; decide)
  have link := Readable.slice h.stackRead 176 8 (by change 184 ≤ 304; decide)
  constructor
  · intro off width fit
    have rights := checked_access false left.extent left.read off width fit
    rw [← called.left_region ctx] at rights
    exact rights
  · intro off width fit
    have rights := checked_access false right.extent right.read off width fit
    rw [← called.right_region ctx] at rights
    exact rights
  · intro off width fit
    have rights := checked_access false table.extent table.read off width fit
    rw [← called.table_region ctx] at rights
    exact rights
  · intro off width fit
    have rights := checked_access true dest.extent dest.write off width fit
    rw [← called.result_region ctx] at rights
    exact rights
  · intro off fit
    have rights := checked_access false savedRead.extent savedRead.read off 8 fit
    rw [← scratch_base called ctx] at rights
    exact rights
  · intro off fit
    have rights := checked_access true savedWrite.extent savedWrite.write off 8 fit
    rw [← scratch_base called ctx] at rights
    exact rights
  · have rights := checked_access false link.extent link.read 0 8 (by change 8 ≤ 8; decide)
    rw [← called.link_region ctx, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at rights
    exact rights

theorem WrapperEntry.product_slot {s t : Cpu} {a : Authority} (h : WrapperEntry s a)
    (ctx : ProductContext s t) : DataPermitted a ⟨true, t.regs.get .rsp - 8#64, 8⟩ := by
  rw [ctx.stack, BitVec.sub_sub]
  exact h.power_slot

end Discv5.Imported.Secp256k1PointAffine.X86_64
