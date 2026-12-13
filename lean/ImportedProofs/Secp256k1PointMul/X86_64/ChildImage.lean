import ImportedProofs.Secp256k1PointMul.X86_64.Shared

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64.Linked (CodeAuthority)

def childModulus (base : Val) : Region := regionSlice (modulus base) 0 40

theorem double_modulus (base : Val) :
    Secp256k1PointDouble.X86_64.modulus (doubleBase base) = childModulus base := by
  unfold Secp256k1PointDouble.X86_64.modulus doubleBase childModulus regionSlice modulus
  simp only [BitVec.add_assoc]
  rfl

theorem add_modulus (base : Val) :
    Secp256k1PointAdd.X86_64.modulus (addBase base) = childModulus base := by
  unfold Secp256k1PointAdd.X86_64.modulus addBase childModulus regionSlice modulus
  simp only [BitVec.add_assoc]
  rfl

theorem double_b3 (base : Val) :
    Secp256k1PointDouble.X86_64.b3 (doubleBase base) = b3 base := by
  unfold Secp256k1PointDouble.X86_64.b3 doubleBase b3 Secp256k1PointAdd.X86_64.b3 addBase
  simp only [BitVec.add_assoc]
  rfl

theorem childModulus_base (base : Val) : (childModulus base).base = (modulus base).base :=
  BitVec.add_zero _

theorem childModulus_valid {base : Val} (h : (modulus base).Valid) :
    (childModulus base).Valid :=
  regionSlice_valid _ _ _ h (by decide : 0 + 40 ≤ 72)

theorem childModulus_inside {base : Val} (h : (modulus base).Valid) (p : Val) :
    (childModulus base).Contains p → (modulus base).Contains p :=
  regionSlice_inside _ _ _ h (by decide : 0 + 40 ≤ 72) p

theorem double_region (base : Val) (i : DoubleImage) :
    Secp256k1PointDouble.X86_64.imageRegion (doubleBase base) i = imageRegion base (.double i) := rfl

theorem add_region (base : Val) (i : AddImage) :
    Secp256k1PointAdd.X86_64.imageRegion (addBase base) i = imageRegion base (.add i) := rfl

def childOffset : Image → Nat
  | .wrapper => 0
  | .double .wrapper => doubleOffset
  | .add .wrapper => addOffset
  | .double (.child op) => doubleOffset + Secp256k1PointDouble.X86_64.childOffset op
  | .add (.child op) => addOffset + Secp256k1PointAdd.X86_64.childOffset op

theorem image_address_at (base : Val) (i : Image) :
    imageAddress base i = base + BitVec.ofNat 64 (childOffset i) := by
  cases i with
  | wrapper => exact (BitVec.add_zero _).symm
  | add i =>
    cases i with
    | wrapper => rfl
    | child op =>
      change base + BitVec.ofNat 64 addOffset + BitVec.ofNat 64 (Secp256k1PointAdd.X86_64.childOffset op) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
  | double i =>
    cases i with
    | wrapper => rfl
    | child op =>
      change base + BitVec.ofNat 64 doubleOffset + BitVec.ofNat 64 (Secp256k1PointDouble.X86_64.childOffset op) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl

private theorem offset_outside (base : Val) (i : Image) (ret : Val)
    (outside : byteLength (imageBytes i) ≤ (ret - BitVec.ofNat 64 (childOffset i)).toNat) :
    ¬(imageRegion base i).Contains (base + ret) := by
  intro h
  change (imageAddress base i).toNat ≤ (base + ret).toNat ∧
    (base + ret).toNat < (imageAddress base i).toNat + byteLength (imageBytes i) at h
  have delta : (base + ret - imageAddress base i) = ret - BitVec.ofNat 64 (childOffset i) := by
    rw [image_address_at]
    bv_omega
  rw [← delta, BitVec.toNat_sub_of_le] at outside
  · omega
  · exact h.1

set_option maxRecDepth 20000 in
theorem double_return_outside (base : Val) (i : DoubleImage) :
    ¬(imageRegion base (.double i)).Contains (base + 0x129#64) := by
  apply offset_outside
  cases i with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

set_option maxRecDepth 20000 in
theorem add_return_outside (base : Val) (i : AddImage) :
    ¬(imageRegion base (.add i)).Contains (base + 0x13e#64) := by
  apply offset_outside
  cases i with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem wrapper_canonical {base : Val} (inv : Invocation base) {j : Nat} (inside : j < 502) :
    canonical (base + BitVec.ofNat 64 j) = true :=
  ((inv.code .wrapper).code j (by change j < byteLength instructions; rwa [image_extent])).1

end Discv5.Imported.Secp256k1PointMul.X86_64
