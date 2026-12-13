import Proofs.Discv5IDVerifyKey
import Proofs.Discv5IDVerifyECDSA
import Proofs.Discv5IDVerifySHA256

namespace Discv5.IDVerify

open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Networking.Discv5 (idVerify idSignatureHash)
open Discv5.Imported
open Secp256k1PointDouble (FieldElement)
open Secp256k1LiftX (liftX ProjectivePoint successful_point rhs prime)

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

attribute [local irreducible] Ecdsa.verify Secp256k1Verify.inverse
  Secp256k1Verify.verificationPoint Input.digest

def Input.supplierInput (input : Input) : Secp256k1Verify.Input :=
  Secp256k1Verify.inputOfBytes input.publicKey.toList input.digest.toList input.signature.data.toList

private theorem key_valid {tag x : Nat} {q : Point} {p : ProjectivePoint}
    (found : liftX tag x = some p) (view : affine q = liftedAffine p) :
    q ≠ .infinity ∧ q.isOnCurve = true := by
  obtain ⟨_, _, _, _, _, _, square⟩ := successful_point tag x p found
  have xcoord : p.x = x := (successful_point tag x p found).2.2.1
  cases q with
  | infinity => cases view
  | affine u v =>
    change some ((u : FieldElement), (v : FieldElement)) =
      some ((p.x : FieldElement), (p.y : FieldElement)) at view
    obtain ⟨equalU, equalV⟩ := Prod.mk.inj (Option.some.inj view)
    refine ⟨by simp, (affine_onCurve u v).mpr ?_⟩
    let xField : FieldElement := u
    let yField : FieldElement := v
    change Secp256k1PublicKey.curve.Equation xField yField
    rw [WeierstrassCurve.Affine.equation_iff]
    change yField ^ 2 + 0 * xField * yField + 0 * yField =
      xField ^ 3 + 0 * xField ^ 2 + 0 * xField + 7
    simp only [zero_mul, add_zero]
    have equalX : xField = (x : FieldElement) := equalU.trans (congrArg (fun n : Nat => (n : FieldElement)) xcoord)
    have equalY : yField = (p.y : FieldElement) := equalV
    rw [equalX, equalY]
    have sq := congrArg (fun n : Nat => (n : ZMod prime)) square
    change ((p.y ^ 2 % prime : Nat) : ZMod prime) = (rhs x : ZMod prime) at sq
    unfold rhs at sq
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_pow] at sq
    exact sq

theorem linked_reference (input : Input) :
    Secp256k1Verify.reference input.supplierInput = reference input := by
  let decoded := input.supplierInput
  have view := import_decoded input
  change input.decodedKey.toOption.map affine =
    (liftX decoded.tag decoded.x).map liftedAffine at view
  cases key : input.decodedKey with
  | error invalid =>
    have native : liftX decoded.tag decoded.x = none := by
      cases found : liftX decoded.tag decoded.x with
      | none => rfl
      | some p => rw [key, found] at view; cases view
    rw [reference, key, ← show decoded = input.supplierInput from rfl,
      Secp256k1Verify.invalid_key_priority decoded native]
  | ok q =>
    cases native : liftX decoded.tag decoded.x with
    | none => rw [key, native] at view; cases view
    | some p =>
      have projected : affine q = liftedAffine p := by
        rw [key, native] at view
        exact Option.some.inj view
      obtain ⟨nonzero, onCurve⟩ := key_valid native projected
      rw [reference, key]
      unfold idVerify
      rw [signature_size]
      change Secp256k1Verify.reference decoded = _
      rw [Secp256k1Verify.reference, native]
      simp only [show ((64 : Nat) == 64) = true from rfl, Bool.true_and]
      have digest : idSignatureHash ⟨input.challenge.toArray⟩ input.ephemeralKey input.destination =
          input.digest := by unfold Input.digest; rfl
      rw [digest]
      change Secp256k1Verify.Result.checked _ = .checked
        (Ecdsa.isLowS decoded.s && Ecdsa.verify q input.digest decoded.r decoded.s)
      rw [verify_signature q onCurve nonzero]
      rw [projected]
      rfl

end Discv5.IDVerify
