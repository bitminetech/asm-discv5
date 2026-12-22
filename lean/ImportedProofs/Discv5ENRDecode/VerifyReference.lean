import Proofs.Discv5IDVerifySupplierMemory

namespace Discv5.IDVerify.Supplier

open Discv5.Imported
open Discv5.Imported.Secp256k1LiftX (liftX)
open Discv5.Imported.Secp256k1Verify (inputOfBytes)
open Discv5.Imported.Secp256k1Sign.Supplier (read)
open Discv5.DeriveKeys.Supplier (convert)
open EthLibIdentity.Cryptography.Secp256k1

set_option maxRecDepth 32000
set_option maxHeartbeats 3800000
attribute [local irreducible] Ecdsa.verify Secp256k1Verify.inverse
  Secp256k1Verify.verificationPoint EthLib.Cryptography.Secp256k1.Ecdsa.verify

/-- The ENR verifier consumes the Keccak digest directly. The equivalence holds
    for every digest, independently of how the caller encoded the signed bytes. -/
theorem raw_reference (key : Vector UInt8 33) (hash : Vector UInt8 32) (sig : Vector UInt8 64) :
    result (Crypto.Secp256k1.Verify.reference key hash sig) =
      Secp256k1Verify.reference (inputOfBytes key.toList hash.toList sig.toList) := by
  let i : Input := ⟨key,Vector.replicate 63 0,Vector.replicate 1064 0,Vector.replicate 32 0⟩
  let decoded := inputOfBytes key.toList hash.toList sig.toList
  have pk := decoded_key i
  change (EthLib.Cryptography.Secp256k1.Point.decode ⟨key.toArray⟩).toOption.map convert =
    i.decodedKey.toOption at pk
  have view := import_decoded i
  change i.decodedKey.toOption.map affine =
    (liftX decoded.tag decoded.x).map liftedAffine at view
  rw [Crypto.Secp256k1.Verify.reference]
  cases k : EthLib.Cryptography.Secp256k1.Point.decode ⟨key.toArray⟩ with
  | error e =>
    rw [k] at pk
    rw [← pk] at view
    cases h : liftX decoded.tag decoded.x with
    | none => exact (Secp256k1Verify.invalid_key_priority decoded h).symm
    | some p => rw [h] at view; cases view
  | ok q =>
    rw [k] at pk
    have match_key : i.decodedKey = .ok (convert q) := by
      cases h : i.decodedKey with
      | error _ => rw [h] at pk; cases pk
      | ok r => rw [h] at pk; exact congrArg Except.ok (Option.some.inj pk).symm
    obtain ⟨nz,valid⟩ := key_valid match_key
    rw [match_key] at view
    cases h : liftX decoded.tag decoded.x with
    | none => rw [h] at view; cases view
    | some p =>
      rw [h] at view
      have projected : affine (convert q) = liftedAffine p := Option.some.inj view
      dsimp only
      rw [read,read,verify q nz valid]
      change Secp256k1Verify.Result.checked
        (Ecdsa.isLowS decoded.s && Ecdsa.verify (convert q) hash decoded.r decoded.s) =
        Secp256k1Verify.reference decoded
      rw [verify_signature _ valid nz,projected,Secp256k1Verify.reference,h]
      rfl

open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.LiftX (bytesAt)
open AES128GHASH.RV64 (octets)

abbrev RawInput := List UInt8 × List UInt8 × List UInt8

def rawInput (m : Arm64.Memory) (key hash sig : Word) : RawInput :=
  (octets m key 33, octets m hash 32, octets m sig 64)

def rawResult (x : RawInput) :=
  Secp256k1Verify.reference (inputOfBytes x.1 x.2.1 x.2.2)

theorem raw_memory (m : Arm64.Memory) (key hash sig : Word) :
    result (Crypto.Secp256k1.Verify.reference (bytesAt m key) (digestAt m hash)
      (digestAt m sig ++ digestAt m (sig + 32#64))) = rawResult (rawInput m key hash sig) := by
  have both := List.take_append_drop 32 (octets m sig 64)
  rw [octets_take _ _ _ _ (by decide),octets_drop] at both
  rw [raw_reference,Vector.toList_append]
  simpa only [bytesAt,digestAt,Vector.toList,List.toList_toArray,rawResult,rawInput] using
    congrArg (fun xs => Secp256k1Verify.reference (inputOfBytes (octets m key 33) (octets m hash 32) xs)) both

theorem raw_same {m n key hash sig other msg sign}
    (same : rawInput m key hash sig = rawInput n other msg sign) :
    bytesAt m key = bytesAt n other ∧ digestAt m hash = digestAt n msg ∧
    digestAt m sig = digestAt n sign ∧
    digestAt m (sig + 32#64) = digestAt n (sign + 32#64) := by
  simp only [rawInput, Prod.mk.injEq] at same
  obtain ⟨k,d,s⟩ := same
  have first := congrArg (List.take 32) s
  have last := congrArg (List.drop 32) s
  rw [octets_take _ _ _ _ (by decide),octets_take _ _ _ _ (by decide)] at first
  rw [octets_drop,octets_drop] at last
  refine ⟨?_,?_,?_,?_⟩
  · simp only [bytesAt,k]
  · simp only [digestAt,d]
  · simp only [digestAt,first]
  · change octets m (sig + 32#64) 32 = octets n (sign + 32#64) 32 at last
    simp only [digestAt,last]

end Discv5.IDVerify.Supplier
