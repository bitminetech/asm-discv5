import Proofs.Discv5DeriveKeysReference
import Proofs.Secp256k1LiftX.Decode
import Reference.Secp256k1ECDH
import ImportedProofs.Secp256k1Sign.SupplierNonce

namespace Discv5.DeriveKeys.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open Crypto.Secp256k1.LiftX
open EthLib.Base.ByteOrder
open Imported.Secp256k1PointDouble (FieldElement)
open Imported.Secp256k1PublicKey (validScalar)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] Fp.pow EthLib.Cryptography.Secp256k1.Fp.pow
  Point.mul EthLib.Cryptography.Secp256k1.Point.mul

def convert : EthLib.Cryptography.Secp256k1.Point → Point
  | .infinity => .infinity
  | .affine x y => .affine x y

private theorem root_value (x : Fp) : candidateY x = Fp.pow (x * x * x + 7) exponent := by
  exact (EthLib.Cryptography.Secp256k1.Fp.toZMod_pow (rhs x) exponent
    (by decide +kernel)).trans (IDVerify.fp_pow (x * x * x + 7) exponent (by decide +kernel)).symm

private def candidate (x y : Fp) (odd : Bool) : Option Point :=
  if y * y = rhs x then some (.affine x (chooseRoot y odd)) else none

private theorem candidate_eq (x y : Fp) (odd : Bool) :
    (if y * y = rhs x then
      some (EthLib.Cryptography.Secp256k1.Point.affine x (chooseRoot y odd))
      else none).map convert = candidate x y odd := by
  unfold candidate
  split <;> rfl

private theorem chosen (x y : Fp) (odd : Bool) :
    candidate x y odd =
    (match (if y * y = rhs x then some y else none) with
      | none => Except.error Secp256k1Error.noPointWithX
      | some beta => Except.ok (Point.affine x
        (if decide (beta.val % 2 = 1) = odd then beta else -beta))).toOption := by
  unfold candidate
  split <;> rfl

private theorem recover_value (x : Fp) (odd : Bool) :
    (recover x odd).map convert = (Point.decompress x odd).toOption := by
  exact (candidate_eq x (candidateY x) odd).trans
    ((congrArg (fun y => candidate x y odd) (root_value x)).trans
      (chosen x (Fp.pow (x * x * x + 7) exponent) odd))

theorem peer_value (i : Input) :
    (peer i.publicKey).map convert = i.peer.toOption := by
  have read (l : List UInt8) : ofBE l = ofBytesBE l := ofBE_eq_foldl l
  rw [peer_eq,parsed,xValue,read]
  have len : i.publicKey.toList.length = 33 := by simp
  have top : i.publicKey[0] = i.publicKey.toList.headD 0 := by
    change i.publicKey.toList[0]'(by simp) = _
    have aux (xs : List UInt8) (h : 0 < xs.length) : xs[0] = xs.headD 0 := by
      cases xs with
      | nil => contradiction
      | cons _ _ => rfl
    exact aux _ _
  rw [top,Input.peer,Point.decode]
  rw [show i.publicKey.toArray.toList = i.publicKey.toList from rfl]
  cases h : i.publicKey.toList with
  | nil => simp [h] at len
  | cons tag tail =>
    have size : tail.length = 32 := by rw [h,List.length_cons] at len;omega
    have ne : tail ≠ [] := fun e => by simp [e] at size
    simp only [List.headD_cons,List.drop_succ_cons,List.drop_zero,ne,and_false,
      if_false,size,if_true]
    by_cases bound : ofBytesBE tail < Fp.modulus
    · rw [dif_pos (show ofBytesBE tail < EthLib.Cryptography.Secp256k1.Fp.modulus from bound)]
      by_cases two : tag = 2
      · subst tag
        simp only [true_or, Fp.ofBytes,bound,↓reduceDIte,↓reduceIte,bind,Except.bind]
        exact recover_value ⟨_,bound⟩ false
      · by_cases three : tag = 3
        · subst tag
          simp only [if_neg two,or_true,Fp.ofBytes,bound,↓reduceDIte,↓reduceIte,bind,Except.bind]
          exact recover_value ⟨_,bound⟩ true
        · simp only [two,three,or_self,↓reduceIte]
          rfl
    · rw [dif_neg (show ¬ ofBytesBE tail < EthLib.Cryptography.Secp256k1.Fp.modulus from bound)]
      simp only [Fp.ofBytes,bound,↓reduceDIte]
      split <;> rfl

private theorem group_value (p : EthLib.Cryptography.Secp256k1.Point)
    (h : (convert p).isOnCurve = true) :
    p.isOnCurve = true ∧ IDVerify.toGroup (convert p) h = p.toPoint := by
  cases p with
  | infinity => exact ⟨rfl,rfl⟩
  | affine x y =>
    have ok : (EthLib.Cryptography.Secp256k1.Point.affine x y).isOnCurve = true := by
      rw [EthLib.Cryptography.Secp256k1.Point.isOnCurve_affine]
      change (y * y == x * x * x + 7) = true at h
      rw [beq_iff_eq] at h
      exact h
    exact ⟨ok,(EthLib.Cryptography.Secp256k1.Point.toPoint_affine ok).symm⟩

theorem product (k : Fn) (p : EthLib.Cryptography.Secp256k1.Point)
    (h : (convert p).isOnCurve = true) :
    convert (EthLib.Cryptography.Secp256k1.Point.mul k p) = Point.mul k (convert p) := by
  obtain ⟨valid,same⟩ := group_value p h
  rw [IDVerify.mul_group k h,same]
  refine Eq.trans ?_ (congrArg IDVerify.fromGroup
    (EthLib.Cryptography.Secp256k1.Point.toPoint_mul k valid))
  have ok := EthLib.Cryptography.Secp256k1.Point.isOnCurve_mul k valid
  cases eq : EthLib.Cryptography.Secp256k1.Point.mul k p with
  | infinity => rfl
  | affine x y =>
    rw [eq] at ok
    rw [EthLib.Cryptography.Secp256k1.Point.toPoint_affine ok]
    rfl

open Crypto.Secp256k1.ECDH (Outcome derive encodeResult)

def output : Outcome → Option ByteArray
  | .shared v => some ⟨v.toArray⟩
  | _ => none

def code : Outcome → Nat
  | .shared _ => 0
  | .invalidPeer => 5
  | .invalidScalar => 4

theorem encode (x y : Fp) :
    output (encodeResult (.affine x y)) = some (Point.affine x y).encodeCompressed := by
  have h := Imported.Secp256k1Sign.Supplier.int_octets x.val
  change ByteArray.mk (toBE 32 x.val).toArray = ByteArray.mk (toBytesBE 32 x.val).toArray at h
  simp only [output,encodeResult,Vector.toArray_append,ByteArray.mk.inj h,Point.encodeCompressed,Fp.toBytes]
  have push (b : UInt8) (l : List UInt8) : #[b] ++ l.toArray = (b :: l).toArray := by
    apply Array.toList_inj.mp
    simp
  rw [push]
  rcases (show y.val % 2 = 0 ∨ y.val % 2 = 1 by omega) with even | odd
  · rw [even]; rfl
  · rw [odd]; rfl

private theorem valid_peer {i : Input} {p} (hp : i.lift = some p) :
    ∃ q, peer i.publicKey = some q ∧ i.peer = .ok (convert q) ∧
      convert q ≠ .infinity ∧ (convert q).isOnCurve = true := by
  obtain ⟨r, hr, _, nz, valid⟩ := peer_of_lift hp
  have h := peer_value i
  rw [hr] at h
  cases eq : peer i.publicKey with
  | none => rw [eq] at h; cases h
  | some q =>
    rw [eq] at h
    have same : convert q = r := Option.some.inj h
    exact ⟨q,rfl,by rw [same];exact hr,by rw [same];exact nz,by rw [same];exact valid⟩

private theorem shared {i : Input} {p} (hp : i.lift = some p) (ok : validScalar i.scalar) :
    output (derive i.publicKey i.scalar) = sharedPoint i := by
  obtain ⟨q,hq,pk,nz,valid⟩ := valid_peer hp
  rw [derive,hq,sharedPoint,pk]
  dsimp only
  rw [dif_pos (show 0 < i.scalar ∧ i.scalar < EthLib.Cryptography.Secp256k1.Fn.modulus from ok),
      dif_pos (show 0 < i.scalar ∧ i.scalar < Fn.modulus from ok)]
  let k : Fn := ⟨i.scalar,ok.2⟩
  rw [EthLibIdentity.Networking.Discv5.ecdh, if_neg nz, valid]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [← product k q valid]
  change output (encodeResult (EthLib.Cryptography.Secp256k1.Point.mul k q)) = _
  cases EthLib.Cryptography.Secp256k1.Point.mul k q with
  | infinity => rfl
  | affine x y => exact encode x y

theorem supplier_ecdh (i : Input) :
    let r := Crypto.Secp256k1.ECDH.reference i.publicKey i.privateKey
    ECDH i (code r) (output r) := by
  have read : ofBE i.privateKey.toList = i.scalar := ofBE_eq_foldl _
  simp only [Crypto.Secp256k1.ECDH.reference,read]
  cases hp : i.lift with
  | none =>
    have absent : peer i.publicKey = none := by
      have a := lift_agrees i
      rw [← peer_value,hp] at a
      cases eq : peer i.publicKey with
      | none => rfl
      | some q => rw [eq] at a; cases a
    rw [derive,absent]
    exact ECDH.invalidPeer hp
  | some p =>
    by_cases ok : validScalar i.scalar
    · obtain ⟨x,y,mul,secret⟩ := accepted hp ok
      have agree := (shared hp ok).trans secret
      rw [agree]
      have success : code (derive i.publicKey i.scalar) = 0 := by
        cases e : derive i.publicKey i.scalar with
        | shared _ => rfl
        | invalidPeer | invalidScalar => rw [e] at agree; cases agree
      rw [success]
      exact ECDH.success hp ok mul
    · obtain ⟨q,hq,_⟩ := valid_peer hp
      rw [derive,hq]
      dsimp only
      rw [dif_neg (show ¬ (0 < i.scalar ∧ i.scalar < EthLib.Cryptography.Secp256k1.Fn.modulus) from ok)]
      exact ECDH.invalidScalar hp ok

end Discv5.DeriveKeys.Supplier
