import ImportedProofs.Secp256k1PublicKey.ARM64.PreparedEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Secp256k1PointMul.ARM64 (codeRegion addOffset doubleOffset outside_of_distance)

private def childOffset : Mul → Nat
  | .wrapper => mulOffset
  | .add .wrapper => mulOffset + addOffset
  | .add (.child op) => mulOffset + addOffset + Secp256k1PointAdd.ARM64.childOffset op
  | .double .wrapper => mulOffset + doubleOffset
  | .double (.child op) => mulOffset + doubleOffset + Secp256k1PointDouble.ARM64.childOffset op

private theorem text_start (base : Addr) (i : Mul) :
    (codeRegion (mulBase base) i).base = base + BitVec.ofNat 64 (childOffset i) := by
  cases i with
  | wrapper => rfl
  | add i =>
    cases i <;> simp only [childOffset, codeRegion, mulBase, Secp256k1PointMul.ARM64.addBase,
      Secp256k1PointAdd.ARM64.codeRegion, BitVec.ofNat_add, BitVec.add_assoc]
  | double i =>
    cases i <;> simp only [childOffset, codeRegion, mulBase, Secp256k1PointMul.ARM64.doubleBase,
      Secp256k1PointDouble.ARM64.codeRegion, BitVec.ofNat_add, BitVec.add_assoc]

private theorem text_bounds (i : Mul) :
    0xe00 ≤ childOffset i ∧ childOffset i < 0x2000 ∧ (codeRegion 0 i).bytes ≤ 0x1000 := by
  cases i with
  | wrapper => decide
  | add i => cases i with
    | wrapper => decide
    | child op => cases op <;> decide
  | double i => cases i with
    | wrapper => decide
    | child op => cases op <;> decide

private theorem size_base (base : Addr) (i : Mul) : (codeRegion base i).bytes = (codeRegion 0 i).bytes := by
  cases i with
  | wrapper => rfl
  | add i => cases i <;> simp only [codeRegion, Secp256k1PointAdd.ARM64.codeRegion]
  | double i => cases i <;> simp only [codeRegion, Secp256k1PointDouble.ARM64.codeRegion]

theorem return_outside_mul (base : Addr) (i : Mul) :
    ¬ (codeRegion (mulBase base) i).Contains (base + 0xe0#64) := by
  obtain ⟨lo, hi, size⟩ := text_bounds i
  apply outside_of_distance
  rw [text_start, Crypto.ARM64.Imported.bv_add_sub_add_left, size_base,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : childOffset i < 2 ^ 64)]
  change (codeRegion 0 i).bytes ≤ (2 ^ 64 - childOffset i + 224) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Discv5.Imported.Secp256k1PublicKey.ARM64
