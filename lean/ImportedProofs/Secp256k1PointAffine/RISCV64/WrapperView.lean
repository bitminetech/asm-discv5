import ImportedProofs.Secp256k1PointAffine.RISCV64.Public

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

theorem wrapper_image_region {s : CPU} (r : Image) :
    codeRegion s.pc r = regionSlice (callImage s)
      (match r with | .wrapper => 0 | .exponentiate => exponentiateOffset | .multiply => multiplyOffset)
      (codeRegion s.pc r).bytes := by
  cases r
  · change Region.mk s.pc _ = Region.mk (s.pc + 0#64) _
    rw [BitVec.add_zero]
    rfl
  · rfl
  · change Region.mk ((familyAt s.pc).address .multiply) _ = Region.mk (mulBase s.pc) _
    rw [multiply_address]
    rfl

theorem wrapper_image_fits (s : CPU) (r : Image) :
    (match r with | .wrapper => 0 | .exponentiate => exponentiateOffset | .multiply => multiplyOffset) +
      (codeRegion s.pc r).bytes ≤ 0x918 := by
  cases r
  · change 0 + (codeRegion 0 .wrapper).bytes ≤ 0x918
    decide +kernel
  · change exponentiateOffset + (codeRegion 0 .exponentiate).bytes ≤ 0x918
    decide +kernel
  · change multiplyOffset + (codeRegion 0 .multiply).bytes ≤ 0x918
    decide +kernel

theorem wrapper_code_valid {s : CPU} (c : WrapperEntry s) (r : Image) : (codeRegion s.pc r).Valid := by
  apply (congrArg Region.Valid (wrapper_image_region (s := s) r)).mpr
  exact regionSlice_valid _ _ _ c.imageValid (wrapper_image_fits s r)

theorem wrapper_code_inside {s : CPU} (c : WrapperEntry s) (r : Image) (p : Addr)
    (inside : (codeRegion s.pc r).Contains p) : (callImage s).Contains p := by
  have h := (congrArg (fun reg : Region => reg.Contains p) (wrapper_image_region (s := s) r)).mp inside
  exact regionSlice_inside _ _ _ c.imageValid (wrapper_image_fits s r) p h

noncomputable def wrapperView (s : CPU) : CPU := scopedView (scope s) s

theorem view_wrapper_scope (s : CPU) : scope (wrapperView s) = scope s := rfl

theorem wrapper_octets (s : CPU) : OctetAgreement (wrapperView s) s := view_octets _ _

theorem wrapper_scoped (s : CPU) : ScopedPermissions (scope (wrapperView s)) (wrapperView s).mem :=
  view_scoped _ _

theorem wrapper_public {s t : CPU} (same : SamePublic s t) :
    SamePublic (wrapperView s) (wrapperView t) :=
  ⟨same.pc, same.sp, same.destination, same.source, same.link⟩

theorem WrapperEntry.scoped {s : CPU} (c : WrapperEntry s) : WrapperEntry (wrapperView s) := by
  let sc := scope s
  have octets := (wrapper_octets s).memory
  have code (r : Image) : (wrapperView s).mem.canExec (codeRegion s.pc r).base (codeRegion s.pc r).bytes = true := by
    apply view_executable (c.codeExecutable r)
    intro i hi
    exact .inl (.inr (wrapper_code_inside c r _ (caller_region_contains_offset _ (wrapper_code_valid c r) i hi)))
  have stackR := view_readable (scope := sc) c.stackRead (fun _ h => Or.inr (Or.inl h))
  have stackW := view_writable (scope := sc) c.stackWrite (fun _ h => Or.inl h)
  have outputR := view_readable (scope := sc) c.outputRead (fun _ h => Or.inr (Or.inr h))
  have outputW := view_writable (scope := sc) c.outputWrite (fun _ h => Or.inr h)
  have source := view_readable (scope := sc) c.input (fun _ h => Or.inl (Or.inl h))
  have field := view_readable (scope := sc) c.field (fun p h => Or.inl (Or.inr (field_inside c p h)))
  have exp := view_readable (scope := sc) c.exponent (fun p h => Or.inl (Or.inr (exponent_inside c p h)))
  refine
    ⟨view_loaded c.image, c.imageValid, code, c.codeAligned, stackR, stackW, outputR, outputW, source, field, exp,
      c.stackSize, c.stackAlignment, c.returnAligned, c.stackPoint, c.stackOutput, c.stackCode,
      c.outputPoint, c.outputCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets octets _)).trans c.fieldValue
  · exact (congrArg BitVec.toNat (octets.read64 _)).trans c.n0Value
  · exact (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets octets _)).trans c.montOne
  · exact (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets octets _)).trans c.exponentValue
  · exact (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets octets _)).trans_lt c.xReduced
  · exact (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets octets _)).trans_lt c.yReduced
  · exact (congrArg Crypto.P256.ModAdd.Words.value (limbs_octets octets _)).trans_lt c.zReduced

end Discv5.Imported.Secp256k1PointAffine.RISCV64
