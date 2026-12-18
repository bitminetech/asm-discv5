import ImportedProofs.Secp256k1ECDH.ARM64.Extent

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

private theorem relocate (base : Word) (i : Image) :
    (routine base i).base = base + (routine 0#64 i).base := by
  have shift (d : Nat) : base + BitVec.ofNat 64 d =
      base + (0#64 + BitVec.ofNat 64 d) := by rw [BitVec.zero_add]
  have shift2 (d e : Nat) : base + BitVec.ofNat 64 d + BitVec.ofNat 64 e =
      base + (0#64 + BitVec.ofNat 64 d + BitVec.ofNat 64 e) := by
    rw [BitVec.zero_add, BitVec.add_assoc]
  have shift3 (d e f : Nat) :
      base + BitVec.ofNat 64 d + BitVec.ofNat 64 e + BitVec.ofNat 64 f =
        base + (0#64 + BitVec.ofNat 64 d + BitVec.ofNat 64 e + BitVec.ofNat 64 f) := by
    simp only [BitVec.add_assoc, BitVec.zero_add]
  cases i with
  | wrapper => exact (BitVec.add_zero base).symm
  | mul j =>
    cases j with
    | wrapper => exact shift mulOffset
    | add j =>
      cases j with
      | wrapper => exact shift2 mulOffset Secp256k1PointMul.ARM64.addOffset
      | child op =>
        exact shift3 mulOffset Secp256k1PointMul.ARM64.addOffset
          (Secp256k1PointAdd.ARM64.childOffset op)
    | double j =>
      cases j with
      | wrapper => exact shift2 mulOffset Secp256k1PointMul.ARM64.doubleOffset
      | child op =>
        exact shift3 mulOffset Secp256k1PointMul.ARM64.doubleOffset
          (Secp256k1PointDouble.ARM64.childOffset op)
  | affine j =>
    cases j with
    | affine => exact shift affineOffset
    | exponentiate => exact shift2 affineOffset Secp256k1PointAffine.ARM64.exponentiateOffset
    | multiply => exact shift3 affineOffset Secp256k1PointAffine.ARM64.exponentiateOffset 0xe0
  | lift j =>
    cases j with
    | lift => exact shift2 liftOffset 0
    | arithmetic op => exact shift2 liftOffset op.offset

theorem routineBound_of_valid {s : State} (h : (linked s).Valid) (i : Image) :
    (routine s.pc i).Valid ∧ ∀ p, (routine s.pc i).Contains p → (linked s).Contains p := by
  have same : routine s.pc i =
      regionSlice (linked s) (routine 0#64 i).base.toNat (routine 0#64 i).bytes := by
    have addr := relocate s.pc i
    unfold regionSlice linked
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg₂ Region.mk addr (length_fixed s.pc i)
  rw [same]
  exact ⟨regionSlice_valid _ _ _ h (bounds i),
    regionSlice_inside _ _ _ h (bounds i)⟩

theorem Entry.routineBound {s : State} (h : Entry s) (i : Image) :
    (routine s.pc i).Valid ∧ ∀ p, (routine s.pc i).Contains p → (linked s).Contains p :=
  routineBound_of_valid (s := s) h.imageGrant.valid i

end Discv5.Imported.Secp256k1ECDH.ARM64
