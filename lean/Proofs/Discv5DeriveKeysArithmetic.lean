import Proofs.Discv5DeriveKeysReference
import ImportedProofs.Secp256k1Verify.Point

namespace Discv5.DeriveKeys

open Discv5.Imported
open Secp256k1PointDouble (FieldElement Point Valid montgomeryDecode montgomeryPoint)
open Secp256k1PointAdd (affine)
open Secp256k1PointMul (Accumulates scalarMul)
open Secp256k1PublicKey (validScalar encodeCoordinates)
open Secp256k1Verify (child_affine_x)
open Secp256k1LiftX (ProjectivePoint)

set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def encodedPeer (p : ProjectivePoint) : Point FieldElement :=
  let m := Secp256k1LiftX.montgomeryPoint p
  montgomeryPoint m.x m.y m.z

theorem lift_for_multiplier {i : Input} {p : ProjectivePoint} (lift : i.lift = some p) :
    Valid (encodedPeer p) ∧ affine (encodedPeer p) = IDVerify.liftedAffine p := by
  unfold Input.lift at lift
  exact Secp256k1Verify.lift_valid lift

/-- The multiplier returns a projective point in Montgomery representation.
The affine converter reads precisely these three coordinates. -/
theorem child_arithmetic {i : Input} {p : ProjectivePoint} {x y z : Nat}
    (lift : i.lift = some p) (valid : validScalar i.scalar)
    (mul : Accumulates (encodedPeer p) i.scalar (montgomeryPoint x y z)) :
    let pair := Secp256k1PointAffine.affine x y z
    montgomeryDecode z ≠ 0 ∧
      ECDH i 0 (some ⟨(encodeCoordinates pair.1 pair.2).toArray⟩) := by
  obtain ⟨ax, ay, finite, _⟩ := accepted lift valid
  have computed := mul.2
  rw [(lift_for_multiplier lift).2, finite] at computed
  have nonzero : montgomeryDecode z ≠ 0 := by
    intro zero
    simp [affine, montgomeryPoint, zero] at computed
  simp only [affine, montgomeryPoint, nonzero, if_false, Option.some.injEq, Prod.mk.injEq] at computed
  refine ⟨nonzero, ?_⟩
  simp only [Secp256k1PointAffine.affine, child_affine_x, computed.1, computed.2]
  exact .success lift valid finite

/-- Only the peer and the validity bit influence the path through ECDH.
A failed peer check bypasses the private scalar check entirely. -/
def ecdhStatus (i : Input) : Nat :=
  if i.lift.isSome then if validScalar i.scalar then 0 else 4 else 5

theorem ECDH.status_eq {i code secret} (run : ECDH i code secret) :
    code = ecdhStatus i := by
  cases run with
  | invalidPeer bad => simp [ecdhStatus, bad]
  | invalidScalar lift bad => simp [ecdhStatus, lift, bad]
  | success lift valid _ => simp [ecdhStatus, lift, valid]

theorem public_status {i j : Input} {a b sa sb} (left : ECDH i a sa) (right : ECDH j b sb)
    (peer : i.publicKey = j.publicKey)
    (visible : i.lift.isSome = true → (validScalar i.scalar ↔ validScalar j.scalar)) :
    a = b ∧ sa.isSome = sb.isSome := by
  have lift : i.lift = j.lift := by simp [Input.lift, peer]
  have eq : a = b := by
    rw [left.status_eq, right.status_eq, ecdhStatus, ecdhStatus, ← lift]
    by_cases good : i.lift.isSome = true
    · simp only [if_pos good, visible good]
    · simp only [if_neg good]
  exact ⟨eq, Bool.eq_iff_iff.mpr (by rw [← left.agrees.2.1, ← right.agrees.2.1, eq])⟩

end Discv5.DeriveKeys
