import ImportedProofs.Secp256k1LiftX.X86_64.PowerGeometry
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (read64_write64)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModPow.X86_64 (codeRegion childCodeRegion initialModulus initialInverse initialBase initialOne)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (PowerAdmission Readable.slice Writable.slice)

attribute [local irreducible] CallSite.enter

private theorem power_code_region (s : Cpu) :
    codeRegion (Routine.address s.rip .power) = regionSlice (linkedImage s) 0xde0 (byteLength (Routine.bytes .power)) := by
  rfl

private theorem child_code_region (s : Cpu) :
    childCodeRegion (Routine.address s.rip .power) = regionSlice (linkedImage s) 0xec0 (byteLength (Routine.bytes .multiply)) := by
  unfold childCodeRegion
  rw [show Routine.address s.rip .power + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset =
      Routine.address s.rip .multiply by exact power_uses_multiply s.rip]
  rfl

set_option maxRecDepth 12000 in
theorem Invocation.candidate_admission {s t : Cpu} {a : Authority} {trace}
    (h : Invocation s a) (context : BodyContext s t) (pc : t.rip = s.rip + 0xdf#64)
    (c : Called .candidate s.rip t (CallSite.candidate.enter t))
    (past : LinkedReplay (family s.rip) a s trace (CallSite.candidate.enter t))
    (modulus : initialModulus (CallSite.candidate.enter t) = prime)
    (inverse : initialInverse (CallSite.candidate.enter t) = 0xd838091dd2253531)
    (one : initialOne (CallSite.candidate.enter t) = Crypto.P256.ModPow.encodeMont prime 1)
    (reduced : initialBase (CallSite.candidate.enter t) < prime) :
    PowerAdmission (Routine.address s.rip .power) (CallSite.candidate.enter t) a := by
  obtain ⟨stack, link, result, source, exponent, config⟩ := candidate_layout context pc c
  have ⟨room, aligned⟩ := candidate_room h context c
  have stackOk := h.stackRead.extent
  have frameFits : 0 + 176 ≤ (stackReserve s).bytes := by change _ ≤ 432; decide
  have tableFits : 0x1358 + 72 ≤ (linkedImage s).bytes := by change _ ≤ 0x14e8; decide
  have expFits : 0x14c8 + 32 ≤ (linkedImage s).bytes := by change _ ≤ 0x14e8; decide
  have powerLoaded := past.keeps_code (h.executable .power) (h.code .power)
  have childLoaded := past.keeps_code (h.executable .multiply) (h.code .multiply)
  have childAddress : Routine.address s.rip .power + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset =
      Routine.address s.rip .multiply := power_uses_multiply s.rip
  have readFrame := Readable.slice h.stackRead 0 176 frameFits
  have writeFrame := Writable.slice h.stackWrite 0 176 frameFits
  refine {
    pc := c.pc, live := c.live, code := powerLoaded,
    child := by rw [childAddress]; exact childLoaded,
    codeValid := by rw [power_code_region]; exact regionSlice_valid _ _ _ h.image (by change _ ≤ 0x14e8; decide +kernel),
    childValid := by rw [child_code_region]; exact regionSlice_valid _ _ _ h.image (by change _ ≤ 0x14e8; decide +kernel),
    codeAccess := h.executable .power,
    childAccess := by rw [childAddress]; exact h.executable .multiply,
    available := room, stackAlignment := aligned,
    source := by rw [source]; exact Readable.slice h.stackRead 216 32 (by change _ ≤ 432; decide),
    exponent := by rw [exponent]; exact h.exponent,
    config := by
      rw [config]
      simpa [constantsRegion, regionSlice] using (Readable.slice h.constants 0 72 (by change _ ≤ 104; decide)),
    result := by rw [result]; exact Writable.slice h.stackWrite 248 32 (by change _ ≤ 432; decide),
    link := by rw [link]; exact Readable.slice h.stackRead 176 8 (by change _ ≤ 432; decide),
    frameRead := by rw [stack]; exact readFrame.read,
    frameWrite := by rw [stack]; exact writeFrame.write,
    frameInput := by rw [stack, source]; exact regionSlices_disjoint _ _ _ _ _ stackOk (by decide) (by change _ ≤ 432; decide),
    frameExponent := by
      rw [stack, exponent, exponentRegion]
      exact disjoint_subsets h.stackCode
        (regionSlice_inside _ _ _ stackOk frameFits) (regionSlice_inside _ _ _ h.image expFits),
    frameTable := by
      rw [stack, config]
      exact disjoint_subsets h.stackCode
        (regionSlice_inside _ _ _ stackOk frameFits) (regionSlice_inside _ _ _ h.image tableFits),
    frameResult := by rw [stack, result]; exact regionSlices_disjoint _ _ _ _ _ stackOk (by decide) (by change _ ≤ 432; decide),
    frameLink := by rw [stack, link]; exact regionSlices_disjoint _ _ _ _ _ stackOk (by decide) (by change _ ≤ 432; decide),
    resultLink := by
      rw [result, link]
      intro p hit
      exact regionSlices_disjoint _ 176 8 248 32 stackOk
        (by decide) (by change _ ≤ 432; decide) p hit.symm,
    returnCanonical := by
      unfold Crypto.P256.ModPow.X86_64.returnSlot
      rw [c.stack, c.memory, read64_write64]
      exact h.near 0xf8 (by change _ < 0x14e8; decide),
    modulo := by rw [modulus, inverse]; exact modulus_inverse,
    reduced := by rwa [modulus],
    one := by rwa [modulus]
  }

end Discv5.Imported.Secp256k1LiftX.X86_64
