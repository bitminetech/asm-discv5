import ImportedProofs.Secp256k1ECDH.X86_64.AffineConstants

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointAffine.X86_64 (WrapperEntry callImage)
open Secp256k1PointAffine (inverseExponent)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem Entry.affineAdmission {s u v t : Cpu} {a : Authority} {p} {events}
    (h : Entry s a) (pool : MulPool s) (result : Product s u v p)
    (call : AffineCall s.rip v t)
    (path : LinkedReplay (familyAt s.rip) a s events t) :
    WrapperEntry t a := by
  have slots := affine_stack h result call
  have data := affine_input h result call
  have constants := affine_constants h pool slots data.frame
  have img : ∀ q, (callImage t).Contains q → (linked s).Contains q := by
    rw [slots.image]
    exact regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x23b8; decide)
  have imValid : (callImage t).Valid := by
    rw [slots.image]
    exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x23b8; decide)
  exact {
    live := call.live
    wrapper := by
      rw [call.pc]
      exact path.keeps_code (h.executable (.affine .wrapper)) (h.code (.affine .wrapper))
    wrapperCode := by rw [call.pc]; exact h.executable (.affine .wrapper)
    power := by
      rw [call.pc]
      exact path.keeps_code (h.executable (.affine .exponentiate)) (h.code (.affine .exponentiate))
    powerCode := by rw [call.pc]; exact h.executable (.affine .exponentiate)
    multiplier := by
      rw [call.pc]
      exact path.keeps_code (h.executable (.affine .multiply)) (h.code (.affine .multiply))
    multiplierCode := by rw [call.pc]; exact h.executable (.affine .multiply)
    linkCanonical := by rw [slots.continuation]; exact h.near 0xd2 (by decide)
    linkOutput := h.separate slots.link slots.output (by decide) (by decide)
    imageValid := imValid
    stackAlignment := slots.aligned
    stackRead := by
      rw [slots.scratch]
      exact Readable.slice h.stackRead _ _ (by change _ ≤ 1264; decide)
    stackWrite := by
      rw [slots.scratch]
      exact Writable.slice h.stackWrite _ _ (by change _ ≤ 1264; decide)
    outputRead := by
      rw [slots.output]
      exact Readable.slice h.stackRead _ _ (by change _ ≤ 1264; decide)
    outputWrite := by
      rw [slots.output]
      exact Writable.slice h.stackWrite _ _ (by change _ ≤ 1264; decide)
    input := by
      rw [slots.input]
      exact Readable.slice h.stackRead _ _ (by change _ ≤ 1264; decide)
    field := by
      rw [slots.field]
      exact Readable.slice h.image _ _ (by change _ ≤ 0x23b8; decide)
    exponent := by
      rw [slots.exponent]
      exact Readable.slice h.image _ _ (by change _ ≤ 0x23b8; decide)
    link := by
      rw [slots.link]
      exact Readable.slice h.stackRead _ _ (by change _ ≤ 1264; decide)
    stackSize := slots.available
    stackPoint := h.separate slots.scratch slots.input (by decide) (by decide)
    stackOutput := h.separate slots.scratch slots.output (by decide) (by decide)
    stackCode := h.stackAway (h.substack slots.scratch (by decide)) img
    outputPoint := fun q both => h.separate slots.input slots.output (by decide) (by decide) q both.symm
    outputCode := h.stackAway (h.substack slots.output (by decide)) img
    fieldValue := constants.fieldValue
    n0Value := constants.n0Value
    montOne := constants.montOne
    exponentValue := constants.exponentValue
    xReduced := data.x
    yReduced := data.y
    zReduced := data.z
  }

end Discv5.Imported.Secp256k1ECDH.X86_64
