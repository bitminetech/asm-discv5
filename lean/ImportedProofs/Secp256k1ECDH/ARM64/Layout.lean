import ImportedProofs.Secp256k1ECDH.ARM64.Finish

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PointMul.ARM64 (codeRegion modulus b3)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

private abbrev Child := Secp256k1PointMul.ARM64.Image

private def childOffset (i : Child) := (codeRegion (mulBase 0#64) i).base.toNat
private def childSize (i : Child) := (codeRegion (mulBase 0#64) i).bytes

private theorem child_bounds (i : Child) :
    0xa4 < childOffset i ∧ 0 < childSize i ∧ childOffset i + childSize i ≤ 0x1ac8 := by
  cases i with
  | wrapper => decide +kernel
  | add i | double i =>
    cases i with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem child_slice (s : State) (i : Child) :
    codeRegion (mulBase s.pc) i = regionSlice (linked s) (childOffset i) (childSize i) := by
  have addr : (codeRegion (mulBase s.pc) i).base =
      s.pc + BitVec.ofNat 64 (childOffset i) := by
    unfold childOffset
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases i with
    | wrapper => exact congrArg (s.pc + ·) (BitVec.zero_add _).symm
    | add i | double i =>
      cases i with
      | wrapper => simp only [codeRegion, mulBase, Secp256k1PointMul.ARM64.addBase, Secp256k1PointMul.ARM64.doubleBase,
          Secp256k1PointAdd.ARM64.codeRegion, Secp256k1PointDouble.ARM64.codeRegion,
          BitVec.add_assoc, BitVec.zero_add]
      | child op => simp only [codeRegion, mulBase, Secp256k1PointMul.ARM64.addBase, Secp256k1PointMul.ARM64.doubleBase,
          Secp256k1PointAdd.ARM64.codeRegion, Secp256k1PointDouble.ARM64.codeRegion,
          BitVec.add_assoc, BitVec.zero_add]
  have len : (codeRegion (mulBase s.pc) i).bytes = childSize i := by
    cases i with
    | wrapper => rfl
    | add i | double i => cases i <;> rfl
  exact congrArg₂ Crypto.Baseline.Region.mk addr len

theorem Entry.mulPool {s : State} (h : Entry s)
    (values : MulConstants (mulBase s.pc) s) : MulPool s := by
  have field : Secp256k1PointMul.ARM64.modulus (mulBase s.pc) = regionSlice (linked s) 0x1938 72 := by
    unfold Secp256k1PointMul.ARM64.modulus mulBase regionSlice linked
    rw [BitVec.add_assoc]; rfl
  have triple : b3 (mulBase s.pc) = regionSlice (linked s) 0x1a48 32 := by
    unfold b3 Secp256k1PointAdd.ARM64.b3 Secp256k1PointMul.ARM64.addBase mulBase regionSlice linked
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have baseAlign : s.pc.toNat % 8 = 0 := h.codeAlignment
  have align (off n : Nat) (even : off % 8 = 0) :
      (regionSlice (linked s) off n).base.toNat % 8 = 0 := by
    change (s.pc + BitVec.ofNat 64 off).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, values⟩
  · intro i
    rw [child_slice]
    exact regionSlice_valid _ _ _ h.imageGrant.valid (child_bounds i).2.2
  · intro i
    rw [child_slice]
    exact regionSlice_inside _ _ _ h.imageGrant.valid (child_bounds i).2.2
  · intro i hit
    have lower : (codeRegion (mulBase s.pc) i).base.toNat ≤ (s.pc + 0xa4#64).toNat := hit.1
    rw [child_slice] at lower
    change (s.pc + BitVec.ofNat 64 (childOffset i)).toNat ≤ _ at lower
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add] at lower
    have extent : s.pc.toNat + 0x1ac8 ≤ 2 ^ 64 := h.imageGrant.valid
    obtain ⟨lo, pos, hi⟩ := child_bounds i
    change (s.pc.toNat + childOffset i % 2 ^ 64) % 2 ^ 64 ≤
      (s.pc.toNat + 0xa4) % 2 ^ 64 at lower
    omega
  · rw [field]; exact regionSlice_valid _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  · rw [triple]; exact regionSlice_valid _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  · rw [field]; exact align _ _ (by decide)
  · rw [triple]; exact align _ _ (by decide)
  · rw [field]; exact regionSlice_inside _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)
  · rw [triple]; exact regionSlice_inside _ _ _ h.imageGrant.valid (by change _ ≤ 0x1ac8; decide)

end Discv5.Imported.Secp256k1ECDH.ARM64
