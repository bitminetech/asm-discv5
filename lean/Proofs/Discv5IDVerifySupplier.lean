import Proofs.Discv5DeriveKeysSupplier
import Proofs.Discv5IDVerifyReference
import Proofs.Secp256k1Verify.Check
import ImportedProofs.Secp256k1Sign.SupplierResult

namespace Discv5.IDVerify.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open Discv5.DeriveKeys.Supplier (convert peer_value)
open EthLib.Base.ByteOrder (ofBE)
open Discv5.Imported.Secp256k1Sign.Supplier (hash_int read)
set_option maxRecDepth 26000
set_option maxHeartbeats 3400000
attribute [local irreducible] Point.mul Fn.inv EthLib.Cryptography.Secp256k1.Point.mul
  EthLib.Cryptography.Secp256k1.Fn.inv EthLib.Cryptography.Secp256k1.Point.mulAdd

private theorem unpack (p : EthLib.Cryptography.Secp256k1.Point)
    (valid : p.isOnCurve = true) : convert p = fromGroup p.toPoint := by
  cases p with
  | infinity => rfl
  | affine x y =>
    rw [EthLib.Cryptography.Secp256k1.Point.toPoint_affine valid]
    rfl

private theorem value (p : EthLib.Cryptography.Secp256k1.Point)
    (valid : (convert p).isOnCurve = true) :
    p.isOnCurve = true ∧ toGroup (convert p) valid = p.toPoint := by
  cases p with
  | infinity => exact ⟨rfl,rfl⟩
  | affine x y =>
    have ok : (EthLib.Cryptography.Secp256k1.Point.affine x y).isOnCurve = true := by
      rw [EthLib.Cryptography.Secp256k1.Point.isOnCurve_affine]
      change (y * y == x * x * x + 7) = true at valid
      rw [beq_iff_eq] at valid
      exact valid
    exact ⟨ok,(EthLib.Cryptography.Secp256k1.Point.toPoint_affine ok).symm⟩

theorem combination (p : EthLib.Cryptography.Secp256k1.Point)
    (valid : (convert p).isOnCurve = true) (k l : Fn) :
    convert (EthLib.Cryptography.Secp256k1.Point.mulAdd k
      EthLib.Cryptography.Secp256k1.Point.generator l p) =
    Point.mul k Point.generator + Point.mul l (convert p) := by
  have hg : Point.generator.isOnCurve = true := by decide +kernel
  obtain ⟨ok,same⟩ := value p valid
  have generator := EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator
  have g := (value EthLib.Cryptography.Secp256k1.Point.generator hg).2
  rw [group_add (mul_valid k hg) (mul_valid l valid)]
  have mul (a : Fn) (q : Point) (h : q.isOnCurve = true) :
      toGroup (Point.mul a q) (mul_valid a h) = a.val • toGroup q h := by
    have aux (u : Point) (v : Imported.Secp256k1PublicKey.curve.Point) (hu : u.isOnCurve = true)
        (eq : u = fromGroup v) : toGroup u hu = v := by
      subst u
      cases v <;> rfl
    exact aux _ _ _ (mul_group a h)
  rw [mul k _ hg,mul l _ valid]
  have gen : toGroup Point.generator hg =
      EthLib.Cryptography.Secp256k1.Point.generator.toPoint := g
  rw [gen,same]
  exact (unpack _ (EthLib.Cryptography.Secp256k1.Point.isOnCurve_mulAdd k l generator ok)).trans
    (congrArg fromGroup (EthLib.Cryptography.Secp256k1.Point.toPoint_mulAdd k l generator ok))

private theorem inverse (s : Fn) :
    EthLib.Cryptography.Secp256k1.Fn.inv s = s.inv :=
  (EthLib.Cryptography.Secp256k1.Fn.toZMod_inv s).trans (fn_inverse s).symm

theorem verify (p : EthLib.Cryptography.Secp256k1.Point)
    (nz : convert p ≠ .infinity) (valid : (convert p).isOnCurve = true)
    (hash : Vector UInt8 32) (r s : Nat) :
    EthLib.Cryptography.Secp256k1.Ecdsa.verify p hash r s =
      Ecdsa.verify (convert p) hash r s := by
  have ok : p ≠ .infinity ∧ p.isOnCurve = true :=
    ⟨fun eq => nz (by rw [eq];rfl),(value p valid).1⟩
  unfold EthLib.Cryptography.Secp256k1.Ecdsa.verify EthLib.Cryptography.Ecdsa.Curve.verify Ecdsa.verify
  rw [hash_int]
  by_cases hr : 0 < r ∧ r < Fn.modulus
  · rw [dif_pos (show 0 < r ∧ r < EthLib.Cryptography.Secp256k1.Fn.modulus from hr),dif_pos hr]
    by_cases hs : 0 < s ∧ s < Fn.modulus
    · rw [dif_pos (show 0 < s ∧ s < EthLib.Cryptography.Secp256k1.Fn.modulus from hs),dif_pos hs,
          if_pos ok,if_pos ⟨nz,valid⟩]
      dsimp only [EthLib.Cryptography.Secp256k1.Ecdsa.domain]
      rw [inverse]
      let w : Fn := Fn.inv ⟨s,hs.2⟩
      let k : Fn := Fin.ofNat Fn.modulus (Ecdsa.hashToInt hash) * w
      let l : Fn := (⟨r,hr.2⟩ : Fn) * w
      rw [← combination p valid k l]
      split
      · rename_i h
        have eq : EthLib.Cryptography.Secp256k1.Point.mulAdd k
            EthLib.Cryptography.Secp256k1.Point.generator l p = .infinity := h
        rw [eq];rfl
      · rename_i x y h
        have eq : EthLib.Cryptography.Secp256k1.Point.mulAdd k
            EthLib.Cryptography.Secp256k1.Point.generator l p = .affine x y := h
        rw [eq];rfl
    · rw [dif_neg (show ¬ (0 < s ∧ s < EthLib.Cryptography.Secp256k1.Fn.modulus) from hs),dif_neg hs]
  · rw [dif_neg (show ¬ (0 < r ∧ r < EthLib.Cryptography.Secp256k1.Fn.modulus) from hr),dif_neg hr]

def keyInput (i : Input) : DeriveKeys.Input :=
  ⟨Vector.replicate 32 0,i.publicKey,i.challenge,i.destination,i.destination⟩

theorem decoded_key (i : Input) :
    (Crypto.Secp256k1.LiftX.peer i.publicKey).map convert = i.decodedKey.toOption :=
  peer_value (keyInput i)

theorem key_valid {i : Input} {q : Point} (key : i.decodedKey = .ok q) :
    q ≠ .infinity ∧ q.isOnCurve = true := by
  have h : (keyInput i).peer = .ok q := key
  have a := DeriveKeys.lift_agrees (keyInput i)
  rw [h] at a
  cases lift : (keyInput i).lift with
  | none => rw [lift] at a; cases a
  | some p =>
    obtain ⟨r,hr,_,nz,valid⟩ := DeriveKeys.peer_of_lift lift
    rw [h] at hr
    cases hr
    exact ⟨nz,valid⟩

def result : Option Bool → Imported.Secp256k1Verify.Result
  | none => .invalidKey
  | some b => .checked b

def signature (i : Input) : Vector UInt8 64 := ⟨i.signature.data,signature_size i⟩

theorem supplier_verify (i : Input) :
    result (Crypto.Secp256k1.Verify.reference i.publicKey i.digest (signature i)) = reference i := by
  have pk := decoded_key i
  unfold Crypto.Secp256k1.LiftX.peer at pk
  rw [Crypto.Secp256k1.Verify.reference,reference]
  cases key : EthLib.Cryptography.Secp256k1.Point.decode ⟨i.publicKey.toArray⟩ with
  | error e =>
    rw [key] at pk
    cases h : i.decodedKey with
    | error _ => rfl
    | ok q => rw [h] at pk; cases pk
  | ok q =>
    rw [key] at pk
    have match_key : i.decodedKey = .ok (convert q) := by
      cases h : i.decodedKey with
      | error _ => rw [h] at pk; cases pk
      | ok r => rw [h] at pk; exact congrArg Except.ok (Option.some.inj pk).symm
    obtain ⟨nz,valid⟩ := key_valid match_key
    rw [match_key]
    dsimp only
    rw [read,read,verify q nz valid,EthLibIdentity.Networking.Discv5.idVerify,signature_size]
    rfl

end Discv5.IDVerify.Supplier
