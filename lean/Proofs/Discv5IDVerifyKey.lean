import Proofs.Discv5IDVerifyCurve
import Reference.Discv5IDVerify

namespace Discv5.IDVerify

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported
open Secp256k1LiftX (prime rhs rootCandidate sqrtExponent liftX ProjectivePoint)

set_option maxRecDepth 64000
set_option maxHeartbeats 2300000

attribute [local irreducible] Fp.pow Fp.sqrt liftX

local instance : NeZero prime := ⟨Secp256k1LiftX.prime_pos.ne'⟩

def liftedAffine (result : ProjectivePoint) : Secp256k1PointMul.Affine :=
  some ((result.x : ZMod prime), (result.y : ZMod prime))

private theorem rhs_field (x : ZMod prime) :
    ((rhs x.val : Nat) : ZMod prime) = x * x * x + 7 := by
  rw [rhs, ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val x]
  ring

private theorem root_field (x : ZMod prime) :
    ((rootCandidate x.val : Nat) : ZMod prime) = (x * x * x + 7) ^ sqrtExponent := by
  simp only [rootCandidate, ZMod.natCast_mod, Nat.cast_pow, rhs_field]

private theorem root_bounded (x : Nat) : rootCandidate x < prime :=
  Nat.mod_lt _ Secp256k1LiftX.prime_pos

private theorem square_check (x : ZMod prime) :
    ((rootCandidate x.val : ZMod prime) * (rootCandidate x.val : ZMod prime) =
      x * x * x + 7) ↔ rootCandidate x.val ^ 2 % prime = rhs x.val := by
  rw [← rhs_field, ← Nat.cast_mul, ← pow_two, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show rhs x.val < prime from Nat.mod_lt _ Secp256k1LiftX.prime_pos)]

private theorem parity (tag : UInt8) (valid : tag = 2 ∨ tag = 3) (y : Nat) :
    (decide (y % 2 = 1) = (tag == 3)) ↔ y % 2 = tag.toNat % 2 := by
  rcases valid with rfl | rfl
  · simp only [show ((2 : UInt8) == 3) = false from rfl,
      decide_eq_false_iff_not, show (2 : UInt8).toNat % 2 = 0 from rfl]
    omega
  · simp only [beq_self_eq_true, decide_eq_true_eq, show (3 : UInt8).toNat % 2 = 1 from rfl]

private theorem negative_root (x : ZMod prime) :
    -((rootCandidate x.val : Nat) : ZMod prime) =
      (((prime - rootCandidate x.val) % prime : Nat) : ZMod prime) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (root_bounded x.val).le,
    ZMod.natCast_self, zero_sub]

private def curveValue (x : ZMod prime) : ZMod prime := x * x * x + 7

private def sqrtTest (q y : Fp) : Option Fp :=
  if y * y = q then some y else none

private theorem sqrt_test (q : Fp) :
    Fp.sqrt q = sqrtTest q (Fp.pow q ((Fp.modulus + 1) / 4)) := by
  unfold Fp.sqrt sqrtTest
  rfl

private theorem decode_square (x : ZMod prime) :
    Fp.sqrt (curveValue x) = sqrtTest (curveValue x) (rootCandidate x.val : ZMod prime) := by
  have exponent : (Fp.modulus + 1) / 4 = sqrtExponent := by decide +kernel
  have pow : (Fp.pow (curveValue x) sqrtExponent : ZMod prime) =
      (rootCandidate x.val : ZMod prime) :=
    (fp_pow (curveValue x) sqrtExponent (by decide +kernel)).trans (root_field x).symm
  exact (sqrt_test (curveValue x)).trans (congrArg (sqrtTest (curveValue x))
    ((congrArg (Fp.pow (curveValue x)) exponent).trans pow))

private theorem decompress (x : ZMod prime) (tag : UInt8) (valid : tag = 2 ∨ tag = 3) :
    ((Point.decompress x (tag == 3)).toOption.map affine) =
      (liftX tag.toNat x.val).map liftedAffine := by
  have tagValid : tag.toNat = 2 ∨ tag.toNat = 3 := by
    rcases valid with rfl | rfl <;> simp only [UInt8.toNat_ofNat] <;> decide
  have hx : x.val < prime := x.isLt
  rw [liftX, if_pos ⟨tagValid, hx⟩]
  unfold Point.decompress
  change (match Fp.sqrt (curveValue x) with
      | none => Except.error Secp256k1Error.noPointWithX
      | some (beta : ZMod prime) => Except.ok (Point.affine x
          (if decide (beta.val % 2 = 1) = (tag == 3) then beta else -beta))).toOption.map affine = _
  rw [decode_square]
  let y : ZMod prime := (rootCandidate x.val : ZMod prime)
  have upper : y.val = rootCandidate x.val := by
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (root_bounded _))
  have square : ((rootCandidate x.val : ZMod prime) * (rootCandidate x.val : ZMod prime) = curveValue x) ↔ rootCandidate x.val ^ 2 % prime = rhs x.val :=
    square_check x
  have parityCheck :
      (decide (y.val % 2 = 1) = (tag == 3)) ↔ rootCandidate x.val % 2 = tag.toNat % 2 := by
    exact upper ▸ parity tag valid y.val
  have coordinate : (x.val : ZMod prime) = x := ZMod.natCast_zmod_val x
  by_cases found : rootCandidate x.val ^ 2 % prime = rhs x.val
  · have foundField := square.mpr found
    have yes : sqrtTest (curveValue x) y = some y := by
      unfold sqrtTest
      exact if_pos foundField
    rw [yes]
    simp only [Except.toOption, Option.map_some, affine, if_pos found, liftedAffine]
    change some (some (x, if decide (y.val % 2 = 1) = (tag == 3) then y else -y)) = _
    rw [coordinate]
    by_cases same : rootCandidate x.val % 2 = tag.toNat % 2
    · simp only [if_pos same, if_pos (parityCheck.mpr same)]
      rfl
    · simp only [if_neg same, if_neg (parityCheck.not.mpr same)]
      exact congrArg (fun z => some (some (x, z))) (negative_root x)
  · have absent := square.not.mpr found
    have no : sqrtTest (curveValue x) y = none := by
      unfold sqrtTest
      exact if_neg absent
    rw [no]
    simp only [if_neg found, Except.toOption, Option.map_none]

theorem import_decoded (input : Input) :
    input.decodedKey.toOption.map affine =
      let bytes := input.publicKey.toList
      (liftX (bytes.headD 0).toNat (Secp256k1Verify.readBigEndian bytes.tail)).map liftedAffine := by
  have length : input.publicKey.toList.length = 33 := by simp
  have bytes : input.publicKey.toArray.toList = input.publicKey.toList := rfl
  unfold Input.decodedKey Point.decode
  rw [bytes]
  cases key : input.publicKey.toList with
  | nil => simp [key] at length
  | cons tag tail =>
    have tailLength : tail.length = 32 := by simp_all
    have nonempty : tail ≠ [] := fun empty => by simp [empty] at tailLength
    have coordinate : ofBytesBE tail = Secp256k1Verify.readBigEndian tail := rfl
    simp only [List.headD_cons, List.tail_cons, nonempty, and_false, if_false, tailLength, if_true]
    by_cases valid : tag = 2 ∨ tag = 3
    · rw [if_pos valid, Fp.ofBytes, ← coordinate]
      by_cases representable : ofBytesBE tail < Fp.modulus
      · rw [dif_pos representable]
        let x : ZMod prime := ⟨ofBytesBE tail, representable⟩
        exact decompress x tag valid
      · rw [dif_neg representable,
          Secp256k1LiftX.invalid_encoding _ _ (fun has => representable has.2)]
        rfl
    · have badTag : ¬ (tag.toNat = 2 ∨ tag.toNat = 3) := by
        intro accepted
        apply valid
        exact accepted.imp (fun a => UInt8.toNat_inj.mp a) (fun b => UInt8.toNat_inj.mp b)
      rw [if_neg valid, Secp256k1LiftX.invalid_encoding _ _ (fun has => badTag has.1)]
      rfl

end Discv5.IDVerify
