import ImportedProofs.Secp256k1ECDH.X86_64.Extent

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

private theorem relocate (base : Val) (i : Image) :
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
      | wrapper => exact shift2 mulOffset Secp256k1PointMul.X86_64.addOffset
      | child op =>
        exact shift3 mulOffset Secp256k1PointMul.X86_64.addOffset
          (Secp256k1PointAdd.X86_64.childOffset op)
    | double j =>
      cases j with
      | wrapper => exact shift2 mulOffset Secp256k1PointMul.X86_64.doubleOffset
      | child op =>
        exact shift3 mulOffset Secp256k1PointMul.X86_64.doubleOffset
          (Secp256k1PointDouble.X86_64.childOffset op)
  | affine j =>
    cases j with
    | wrapper => exact shift affineOffset
    | exponentiate => exact shift2 affineOffset Secp256k1PointAffine.X86_64.exponentiateOffset
    | multiply => exact shift3 affineOffset Secp256k1PointAffine.X86_64.exponentiateOffset 0xe0
  | lift j => exact shift2 liftOffset j.offset

theorem routineBound_of_valid {s : Cpu} (h : (linked s).Valid) (i : Image) :
    (routine s.rip i).Valid ∧ ∀ p, (routine s.rip i).Contains p → (linked s).Contains p := by
  have same : routine s.rip i =
      regionSlice (linked s) (routine 0#64 i).base.toNat (routine 0#64 i).bytes := by
    have addr := relocate s.rip i
    unfold regionSlice linked
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg₂ Region.mk addr (length_fixed s.rip i)
  rw [same]
  exact ⟨regionSlice_valid _ _ _ h (bounds i),
    regionSlice_inside _ _ _ h (bounds i)⟩

theorem Entry.routineBound {s : Cpu} {a : Authority} (h : Entry s a) (i : Image) :
    (routine s.rip i).Valid ∧ ∀ p, (routine s.rip i).Contains p → (linked s).Contains p :=
  routineBound_of_valid (s := s) h.image.extent i

end Discv5.Imported.Secp256k1ECDH.X86_64
