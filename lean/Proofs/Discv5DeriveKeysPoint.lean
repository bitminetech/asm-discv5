import Reference.Discv5DeriveKeys
import Proofs.Discv5IDVerifyKey
import ImportedProofs.Secp256k1ECDH.Order

namespace Discv5.DeriveKeys

open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Networking.Discv5 (ecdh)
open Discv5.Imported
open Secp256k1LiftX (liftX successful_point ProjectivePoint prime rhs)
open Secp256k1PointDouble (FieldElement)
open Secp256k1PointMul (scalarMul)
open Secp256k1PublicKey (validScalar encodeCoordinates)
open IDVerify (affine liftedAffine toGroup fromGroup)

set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

def Input.lift (i : Input) :=
  liftX (i.publicKey.toList.headD 0).toNat (ofBytesBE i.publicKey.toList.tail)

theorem lift_agrees (i : Input) :
    i.peer.toOption.map affine = i.lift.map liftedAffine :=
  IDVerify.import_decoded ⟨i.publicKey, i.challenge, Vector.replicate 1064 0, i.recipient⟩

private theorem lifted_valid {i : Input} {q : Point} {p : ProjectivePoint}
    (lift : i.lift = some p) (repr : affine q = liftedAffine p) :
    q ≠ .infinity ∧ q.isOnCurve = true := by
  cases q with
  | infinity => cases repr
  | affine u v =>
    refine ⟨by simp, (IDVerify.affine_onCurve u v).mpr ?_⟩
    change some ((u : FieldElement), (v : FieldElement)) =
      some ((p.x : FieldElement), (p.y : FieldElement)) at repr
    obtain ⟨xEq, yEq⟩ := Prod.mk.inj (Option.some.inj repr)
    unfold Input.lift at lift
    obtain ⟨_, _, x, _, _, _, square⟩ := successful_point _ _ _ lift
    have he := congrArg (fun n : Nat => (n : ZMod prime)) square
    dsimp only [rhs] at he
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_pow] at he
    change Secp256k1PublicKey.curve.Equation (u : FieldElement) (v : FieldElement)
    rw [xEq, yEq, x, WeierstrassCurve.Affine.equation_iff]
    simpa only [Secp256k1PublicKey.curve, zero_mul, add_zero] using he

theorem peer_of_lift {i : Input} {p : ProjectivePoint} (lift : i.lift = some p) :
    ∃ q, i.peer = .ok q ∧ affine q = liftedAffine p ∧ q ≠ .infinity ∧ q.isOnCurve = true := by
  have h := lift_agrees i
  rw [lift] at h
  cases peer : i.peer with
  | error e => rw [peer] at h; cases h
  | ok q =>
    rw [peer] at h
    have repr := Option.some.inj h
    exact ⟨q, rfl, repr, lifted_valid lift repr⟩

theorem reject_peer {i : Input} (bad : i.lift = none) : sharedPoint i = none := by
  have h := lift_agrees i
  rw [bad] at h
  unfold sharedPoint
  cases peer : i.peer with
  | error e => rfl
  | ok q => rw [peer] at h; cases h

theorem reject_scalar {i : Input} (bad : ¬ validScalar i.scalar) : sharedPoint i = none := by
  unfold sharedPoint
  cases i.peer with
  | error e => rfl
  | ok q => exact dif_neg bad

private theorem coordinate_bytes (k n : Nat) :
    toBytesBE k n = List.ofFn (fun j : Fin k => UInt8.ofNat (n / 256 ^ (k - 1 - j.val))) := by
  induction k generalizing n with
  | zero => simp [toBytesBE]
  | succ k ih =>
    rw [toBytesBE, ih, List.ofFn_succ', List.concat_eq_append]
    congr 1
    · apply congrArg List.ofFn
      funext j
      simp only [Fin.val_castSucc, Nat.div_div_eq_div_mul, Nat.succ_sub_one]
      rw [← pow_succ', show k - 1 - j.val + 1 = k - j.val by omega]
    · simp
      exact UInt8.ofNat_mod_size

theorem compressed (x y : Fp) :
    (Point.affine x y).encodeCompressed = ⟨(encodeCoordinates x.val y.val).toArray⟩ := by
  simp only [Point.encodeCompressed, Fp.toBytes, encodeCoordinates]
  rw [coordinate_bytes]
  rcases (show y.val % 2 = 0 ∨ y.val % 2 = 1 by omega) with even | odd
  · rw [even]; rfl
  · rw [odd]; rfl

theorem accepted {i : Input} {p : ProjectivePoint}
    (lift : i.lift = some p) (valid : validScalar i.scalar) :
    ∃ x y : FieldElement, scalarMul (liftedAffine p) i.scalar = some (x, y) ∧
      sharedPoint i = some ⟨(encodeCoordinates x.val y.val).toArray⟩ := by
  obtain ⟨q, peer, repr, nz, curve⟩ := peer_of_lift lift
  let sk : Fn := ⟨i.scalar, valid.2⟩
  have notZero : toGroup q curve ≠ 0 := by
    cases q with
    | infinity => exact (nz rfl).elim
    | affine u v => intro h; cases h
  have finite := Secp256k1ECDH.shared_nonzero _ notZero i.scalar valid
  have prod := IDVerify.affine_mul sk curve
  rw [repr] at prod
  cases mul : Point.mul sk q with
  | infinity =>
    rw [IDVerify.mul_group sk curve] at mul
    change fromGroup (i.scalar • toGroup q curve) = .infinity at mul
    cases eq : i.scalar • toGroup q curve with
    | zero => exact (finite eq).elim
    | some x y h => rw [eq] at mul; cases mul
  | affine x y =>
    rw [mul] at prod
    refine ⟨x, y, prod.symm, ?_⟩
    rw [sharedPoint, peer]
    dsimp only
    rw [dif_pos (show 0 < i.scalar ∧ i.scalar < Fn.modulus from valid)]
    change (ecdh sk q).toOption = _
    rw [ecdh, if_neg nz, curve]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, mul]
    exact congrArg (fun b => some b) (compressed x y)

end Discv5.DeriveKeys
