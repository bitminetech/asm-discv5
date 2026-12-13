import ImportedProofs.Secp256k1PointAffine.X86_64.ProductValues

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModMul.X86_64 (InputValues readLimbs)

structure ProductRun (s t : Cpu) (a : Authority) (site : ProductSite) : Prop where
  serial : ProductReturned site s.rip t (site.out t)
  replay : LinkedReplay (familyAt s.rip) a t (site.trace t) (site.out t)
  value : (readLimbs (site.out t).mem (site.output s).base).value =
    Crypto.P256.ModMul.referenceValue prime (readLimbs t.mem (site.left s).base).value
      (readLimbs t.mem (site.right s).base).value
  frame : ∀ p, ¬(productScratch s).Contains p → ¬(site.output s).Contains p →
    (site.out t).mem.read p = t.mem.read p

attribute [local irreducible] ProductSite.out ProductSite.callee

set_option maxRecDepth 16000 in
theorem WrapperEntry.run_product {s t : Cpu} {a : Authority} (h : WrapperEntry s a)
    (site : ProductSite) (ctx : ProductContext s t)
    (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (wrap : loaded instructions s.rip t)
    (mul : loaded Crypto.P256.ModMul.X86_64.instructions (mulBase s.rip) t)
    (m : (readLimbs t.mem (fieldRecord s).base).value = prime)
    (inv : (t.mem.readSize .q ((fieldRecord s).base + 32#64)).toNat = 0xd838091dd2253531)
    (reduced : (readLimbs t.mem (site.right s).base).value < prime) :
    ProductRun s t a site := by
  have sameBase : ((familyAt s.rip).address .multiply) = mulBase s.rip := by
    change powBase s.rip + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset = mulBase s.rip
    unfold powBase mulBase
    rw [BitVec.add_assoc]
    rfl
  have mr : CodeAuthority Crypto.P256.ModMul.X86_64.instructions (mulBase s.rip) a :=
    sameBase ▸ h.multiplierCode
  have target : canonical (mulBase s.rip) = true := by
    have atStart := (mr.code 0 (by decide +kernel)).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atStart
  have prepared := site.prepare_effect t pc ctx.live
  have called := site.call_effect prepared target
  have vals := called.values ctx h
  have inputs : InputValues (site.callee t) := by
    refine ⟨called.live, ?_, ?_⟩
    · rw [vals.modulus, vals.inverse, m, inv]
      exact record_inverse
    · rw [vals.modulus, vals.right, m]
      exact reduced
  have entryReturn : canonical (site.continueAt s.rip) = true := by
    have fits : site.branchOffset + 5 < Crypto.Keccak256.byteLength instructions := by
      rw [image_extent]
      cases site <;> decide
    exact (h.wrapperCode.code _ fits).1
  obtain ⟨frame, result, apart⟩ := h.product_apart called ctx
  have returned := site.return_effect called inputs frame result apart entryReturn
  have replay := site.linked prepared called pc wrap mul h.wrapperCode mr (h.product_slot ctx)
    inputs (h.product_grants called ctx) returned.live
  refine ⟨returned, replay, ?_, ?_⟩
  · have outAddr : (site.output s).base = t.regs.get .rbx + site.coordinate := by
      rw [ctx.xy]
      cases site <;> rfl
    rw [outAddr, returned.value, vals.modulus, vals.left, vals.right, m]
  · intro p noScratch noResult
    exact returned.frame p (called.stack_region ctx ▸ noScratch) (called.result_region ctx ▸ noResult)

end Discv5.Imported.Secp256k1PointAffine.X86_64
