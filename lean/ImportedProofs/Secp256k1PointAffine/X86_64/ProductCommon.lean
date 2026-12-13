import ImportedProofs.Secp256k1PointAffine.X86_64.ProductRun

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement)

def inverseRegion (s : Cpu) : Region := regionSlice (callStack s) 184 32

def zValue (s : Cpu) : Nat := (readLimbs s.mem ((callInput s).base + 64#64)).value

def inverseValue (s : Cpu) : Nat := Crypto.P256.ModPow.referenceValue prime (zValue s) inverseExponent

structure ProductCommon (s t : Cpu) : Prop where
  ctx : ProductContext s t
  shared : ∀ p, (callInput s).Contains p ∨ (callImage s).Contains p → t.mem.read p = s.mem.read p
  inverse : (readLimbs t.mem (inverseRegion s).base).value = inverseValue s
  one : (readLimbs t.mem (oneRegion s).base).value = 1

private theorem shared_unwritable {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) (p : Val)
    (shared : (callInput s).Contains p ∨ (callImage s).Contains p) : ¬ a.writable p := by
  intro writes
  rcases permissions.write p writes with stack | output
  · exact shared.elim (fun point => h.stackPoint p ⟨stack, point⟩) (fun code => h.stackCode p ⟨stack, code⟩)
  · exact shared.elim (fun point => h.outputPoint p ⟨output, point⟩) (fun code => h.outputCode p ⟨output, code⟩)

theorem WrapperEntry.power_common {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) :
    ProductCommon s ((h.power_admission permissions).invocation.returned) := by
  have entered := power_entry_effect s h.live h.power_target
  have prefixRun := enter_power_replay h.live h.wrapper h.wrapperCode h.entry_data h.power_slot
  let admission := h.power_admission permissions
  have returned := power_return_effect admission entered
  have values := h.power_inputs permissions entered
  have replay := prefixRun.append (power_replay admission)
  have inverse := returned.inverse
  rw [values.field, values.z, values.exponent] at inverse
  have inverseAddr : (inverseRegion s).base = s.regs.get .rsp - 120#64 := by
    rw [inverseRegion, ← power_result_slice entered]
    exact entered.destination
  refine ⟨returned.context, ?_, ?_, h.power_one_value permissions⟩
  · intro p hit
    exact replay.keeps_unwritable p (shared_unwritable h permissions p hit)
  · rwa [inverseAddr]

theorem ProductCommon.field {s t : Cpu} {a : Authority} (common : ProductCommon s t) (h : WrapperEntry s a) :
    (readLimbs t.mem (fieldRecord s).base).value = prime := by
  have same := read_limbs_of_agreement s.mem t.mem (fieldRecord s) h.field.extent
    (by change 32 ≤ 72; decide) fun p hit =>
      common.shared p (.inr (regionSlice_inside _ modulusOffset 72 h.imageValid (by change 0x670 ≤ 0x798; decide) p hit))
  rw [same, h.fieldValue]

theorem ProductCommon.n0 {s t : Cpu} {a : Authority} (common : ProductCommon s t) (h : WrapperEntry s a) :
    (t.mem.readSize .q ((fieldRecord s).base + 32#64)).toNat = 0xd838091dd2253531 := by
  have byteSame (p : Val) (hit : (fieldRecord s).Contains p) :=
    common.shared p (.inr (regionSlice_inside _ modulusOffset 72 h.imageValid (by change 0x670 ≤ 0x798; decide) p hit))
  have same := read_word_of_agreement s.mem t.mem (fieldRecord s) h.field.extent byteSame 32
    (by change 40 ≤ 72; decide)
  rw [same, h.n0Value]

theorem ProductCommon.right_reduced {s t : Cpu} (common : ProductCommon s t) (site : ProductSite) :
    (readLimbs t.mem (site.right s).base).value < prime := by
  cases site
  · exact common.inverse ▸ inverse_result_reduced _
  · exact common.one ▸ (by decide +kernel : 1 < prime)
  · exact common.inverse ▸ inverse_result_reduced _
  · exact common.one ▸ (by decide +kernel : 1 < prime)

private theorem scratch_inside {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∀ p, (productScratch s).Contains p → (callStack s).Contains p :=
  regionSlice_inside _ 128 56 h.stackRead.extent (by change 184 ≤ 304; decide)

theorem ProductSite.output_inside (site : ProductSite) {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∀ p, (site.output s).Contains p → (callOutput s).Contains p :=
  regionSlice_inside _ _ _ h.outputWrite.extent (by change site.coordinateOffset + 32 ≤ 64; cases site <;> decide)

theorem ProductRun.common {s t : Cpu} {a : Authority} {site : ProductSite}
    (run : ProductRun s t a site) (common : ProductCommon s t) (h : WrapperEntry s a) :
    ProductCommon s (site.out t) := by
  refine ⟨run.serial.context common.ctx, ?_, ?_, ?_⟩
  · intro p shared
    refine (run.frame p ?_ ?_).trans (common.shared p shared)
    · intro scratch
      have own := scratch_inside h p scratch
      exact shared.elim (fun point => h.stackPoint p ⟨own, point⟩) (fun code => h.stackCode p ⟨own, code⟩)
    · intro touched
      have own := site.output_inside h p touched
      exact shared.elim (fun point => h.outputPoint p ⟨own, point⟩) (fun code => h.outputCode p ⟨own, code⟩)
  · have fits : 184 + 32 ≤ (callStack s).bytes := by change 216 ≤ 304; decide
    have valid := regionSlice_valid _ _ _ h.stackRead.extent fits
    have same := read_limbs_of_agreement t.mem (site.out t).mem (inverseRegion s) valid
      (by change 32 ≤ 32; decide) fun p hit => run.frame p
        (fun scratch => regionSlices_disjoint _ 128 56 184 32 h.stackRead.extent (by decide) fits p ⟨scratch, hit⟩)
        (fun result => h.stackOutput p ⟨regionSlice_inside _ 184 32 h.stackRead.extent fits p hit, site.output_inside h p result⟩)
    rw [same, common.inverse]
  · have fits : 216 + 32 ≤ (callStack s).bytes := by change 248 ≤ 304; decide
    have valid := regionSlice_valid _ _ _ h.stackRead.extent fits
    have same := read_limbs_of_agreement t.mem (site.out t).mem (oneRegion s) valid
      (by change 32 ≤ 32; decide) fun p hit => run.frame p
        (fun scratch => regionSlices_disjoint _ 128 56 216 32 h.stackRead.extent (by decide) fits p ⟨scratch, hit⟩)
        (fun result => h.stackOutput p ⟨regionSlice_inside _ 216 32 h.stackRead.extent fits p hit, site.output_inside h p result⟩)
    rw [same, common.one]

end Discv5.Imported.Secp256k1PointAffine.X86_64
