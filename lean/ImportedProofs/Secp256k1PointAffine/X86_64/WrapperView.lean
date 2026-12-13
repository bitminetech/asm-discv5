import ImportedProofs.Secp256k1PointAffine.X86_64.Trace

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.Linked (LinkedReplay)

structure ParentBorrow (localScope parent : BorrowScope) : Prop where
  holds : ∀ p, localScope.protected p → parent.protected p
  exclusive : ∀ p, localScope.exclusive p → parent.exclusive p

private theorem image_position (s : Cpu) (img : Image) :
    ((familyAt s.rip).address img = s.rip + BitVec.ofNat 64
      (match img with | .wrapper => 0 | .exponentiate => 0xb0 | .multiply => 0x190)) := by
  cases img
  · simp [familyAt]
  · rfl
  · change powBase s.rip + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset = _
    unfold powBase
    rw [BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
private theorem image_fit (base : Val) (img : Image) :
    (match img with | .wrapper => 0 | .exponentiate => 0xb0 | .multiply => 0x190) +
      byteLength ((familyAt base).bytes img) ≤ 0x798 := by
  cases img
  · change 0 + byteLength instructions ≤ 0x798
    decide +kernel
  · change 0xb0 + byteLength Crypto.P256.ModPow.X86_64.instructions ≤ 0x798
    decide +kernel
  · change 0x190 + byteLength Crypto.P256.ModMul.X86_64.instructions ≤ 0x798
    decide +kernel

theorem WrapperEntry.image_held {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (img : Image) (j : Nat) (inside : j < byteLength ((familyAt s.rip).bytes img)) :
    (scope s).protected ((familyAt s.rip).address img + BitVec.ofNat 64 j) := by
  let off := match img with | .wrapper => 0 | .exponentiate => 0xb0 | .multiply => 0x190
  have fit := image_fit s.rip img
  have position : (familyAt s.rip).address img = s.rip + BitVec.ofNat 64 off := image_position s img
  rw [position, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Or.inl
  apply Or.inr
  apply Or.inl
  exact caller_region_contains_offset _ h.imageValid _ (by change off + j < 0x798; omega)

theorem restricted_scoped (s : BorrowScope) (parent : Authority) :
    ScopedAuthority s (restrictAuthority s parent) :=
  ⟨fun _ p => p.2, fun _ p => p.2, fun _ p => p.2⟩

theorem WrapperEntry.restrict {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    WrapperEntry s (restrictAuthority (scope s) a) := by
  refine {
    live := h.live
    wrapper := h.wrapper
    power := h.power
    multiplier := h.multiplier
    wrapperCode := restricted_code h.wrapperCode (h.image_held .wrapper)
    powerCode := restricted_code h.powerCode (h.image_held .exponentiate)
    multiplierCode := restricted_code h.multiplierCode (h.image_held .multiply)
    imageValid := h.imageValid
    stackRead := restricted_read h.stackRead fun _ hit => .inr (.inl hit)
    stackWrite := restricted_write h.stackWrite fun _ hit => .inl hit
    link := restricted_read h.link fun _ hit => .inl (.inr (.inr hit))
    outputRead := restricted_read h.outputRead fun _ hit => .inr (.inr hit)
    outputWrite := restricted_write h.outputWrite fun _ hit => .inr hit
    input := restricted_read h.input fun _ hit => .inl (.inl hit)
    field := restricted_read h.field fun p hit => .inl (.inr (.inl (regionSlice_inside _ modulusOffset 72
      h.imageValid (by change 0x670 ≤ 0x798; decide) p hit)))
    exponent := restricted_read h.exponent fun p hit => .inl (.inr (.inl (regionSlice_inside _ exponentOffset 32
      h.imageValid (by change 0x798 ≤ 0x798; decide) p hit)))
    stackSize := h.stackSize
    stackAlignment := h.stackAlignment
    linkCanonical := h.linkCanonical
    stackPoint := h.stackPoint
    stackOutput := h.stackOutput
    stackCode := h.stackCode
    outputPoint := h.outputPoint
    outputCode := h.outputCode
    linkOutput := h.linkOutput
    fieldValue := h.fieldValue
    n0Value := h.n0Value
    montOne := h.montOne
    exponentValue := h.exponentValue
    xReduced := h.xReduced
    yReduced := h.yReduced
    zReduced := h.zReduced }

theorem replay_widen {base : Val} {child parent : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (familyAt base) child s events t) (rights : AuthorityWithin child parent) :
    LinkedReplay (familyAt base) parent s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact LinkedReplay.step live fetched form seen (rights.grants grants) ih

end Discv5.Imported.Secp256k1PointAffine.X86_64
