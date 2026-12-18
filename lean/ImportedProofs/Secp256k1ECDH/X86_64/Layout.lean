import ImportedProofs.Secp256k1ECDH.X86_64.Finish

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PointMul.X86_64 (imageRegion modulus b3)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

private abbrev Child := Secp256k1PointMul.X86_64.Image

private def childOffset (i : Child) := (imageRegion (mulBase 0#64) i).base.toNat
private def childSize (i : Child) := (imageRegion (mulBase 0#64) i).bytes

private theorem child_bounds (i : Child) :
    0xc0 < childOffset i ∧ 0 < childSize i ∧ childOffset i + childSize i ≤ 0x23b8 := by
  cases i with
  | wrapper => decide +kernel
  | add i | double i =>
    cases i with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem child_slice (s : Cpu) (i : Child) :
    imageRegion (mulBase s.rip) i = regionSlice (linked s) (childOffset i) (childSize i) := by
  have addr : (imageRegion (mulBase s.rip) i).base =
      s.rip + BitVec.ofNat 64 (childOffset i) := by
    unfold childOffset
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases i with
    | wrapper => exact congrArg (s.rip + ·) (BitVec.zero_add _).symm
    | add i | double i =>
      cases i with
      | wrapper => simp only [imageRegion, mulBase, Secp256k1PointMul.X86_64.addBase, Secp256k1PointMul.X86_64.doubleBase, Secp256k1PointMul.X86_64.imageAddress,
          Secp256k1PointAdd.X86_64.imageAddress, Secp256k1PointDouble.X86_64.imageAddress,
          BitVec.add_assoc, BitVec.zero_add]
      | child op => simp only [imageRegion, mulBase, Secp256k1PointMul.X86_64.addBase, Secp256k1PointMul.X86_64.doubleBase, Secp256k1PointMul.X86_64.imageAddress,
          Secp256k1PointAdd.X86_64.imageAddress, Secp256k1PointDouble.X86_64.imageAddress,
          BitVec.add_assoc, BitVec.zero_add]
  have len : (imageRegion (mulBase s.rip) i).bytes = childSize i := by
    cases i with
    | wrapper => rfl
    | add i | double i => cases i <;> rfl
  exact congrArg₂ Crypto.Baseline.Region.mk addr len

theorem Entry.mulPool {s : Cpu} {a : Authority} (h : Entry s a)
    (valuesAlign : s.rip.toNat % 8 = 0)
    (values : MulConstants (mulBase s.rip) s) : MulPool s := by
  have field : Secp256k1PointMul.X86_64.modulus (mulBase s.rip) = regionSlice (linked s) 0x2228 72 := by
    unfold Secp256k1PointMul.X86_64.modulus mulBase regionSlice linked
    rw [BitVec.add_assoc]; rfl
  have triple : b3 (mulBase s.rip) = regionSlice (linked s) 0x2338 32 := by
    unfold b3 Secp256k1PointAdd.X86_64.b3 Secp256k1PointMul.X86_64.addBase mulBase regionSlice linked
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have baseAlign : s.rip.toNat % 8 = 0 := valuesAlign
  have align (off n : Nat) (even : off % 8 = 0) :
      (regionSlice (linked s) off n).base.toNat % 8 = 0 := by
    change (s.rip + BitVec.ofNat 64 off).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, values⟩
  · intro i
    rw [child_slice]
    exact regionSlice_valid _ _ _ h.image.extent (child_bounds i).2.2
  · intro i
    rw [child_slice]
    exact regionSlice_inside _ _ _ h.image.extent (child_bounds i).2.2
  · intro i hit
    have lower : (imageRegion (mulBase s.rip) i).base.toNat ≤ (s.rip + 0xc0#64).toNat := hit.1
    rw [child_slice] at lower
    change (s.rip + BitVec.ofNat 64 (childOffset i)).toNat ≤ _ at lower
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add] at lower
    have extent : s.rip.toNat + 0x23b8 ≤ 2 ^ 64 := h.image.extent
    obtain ⟨lo, pos, hi⟩ := child_bounds i
    change (s.rip.toNat + childOffset i % 2 ^ 64) % 2 ^ 64 ≤
      (s.rip.toNat + 0xc0) % 2 ^ 64 at lower
    omega
  · rw [field]; exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x23b8; decide)
  · rw [triple]; exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x23b8; decide)
  · rw [field]; exact align _ _ (by decide)
  · rw [triple]; exact align _ _ (by decide)
  · rw [field]; exact regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x23b8; decide)
  · rw [triple]; exact regionSlice_inside _ _ _ h.image.extent (by change _ ≤ 0x23b8; decide)

end Discv5.Imported.Secp256k1ECDH.X86_64
