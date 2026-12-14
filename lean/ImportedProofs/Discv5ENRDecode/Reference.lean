import Reference.Discv5ENRDecodeEthLib
import ImportedProofs.Secp256k1Decompress.Reference
import ImportedProofs.Secp256k1Verify.Spec

namespace Discv5.ENRDecode

open Discv5.Imported

open EthLib.Networking.Enr
open EthLib.Serialization.Rlp (Item)
open EthLib.Cryptography.Hash.Keccak (keccak256)

def decompressKey (key : List UInt8) : Option (List UInt8) :=
  Secp256k1Decompress.reference (key.headD 0).toNat (Secp256k1Decompress.readCoordinate key.tail)

def verifySignature (key digest signature : List UInt8) : Bool :=
  decide (Secp256k1Verify.reference (Secp256k1Verify.inputOfBytes key digest signature) = .checked true)

def checkV4 := checkV4Using decompressKey verifySignature

def reference := referenceUsing checkV4

theorem optionalField_valid {value : Except EnrError (Option α)} {out : α} :
    optionalField value = some out ↔ value = .ok (some out) := by
  cases value with
  | error _ => simp [optionalField]
  | ok field => simp [optionalField]

theorem checkV4_highS {r : Enr} {key : ByteArray}
    (atKey : r.get keySecp256k1 = some (.bytes key))
    (high : Secp256k1Verify.halfOrder < Secp256k1Verify.readBigEndian (r.signature.data.toList.drop 32)) :
    checkV4 r = none := by
  unfold checkV4 checkV4Using decompressKey
  split
  · rfl
  split
  · rfl
  simp only [atKey, bind, Option.bind]
  split
  · rfl
  cases Secp256k1Decompress.reference (key.data.toList.headD 0).toNat
      (Secp256k1Decompress.readCoordinate key.data.toList.tail) with
  | none => rfl
  | some point =>
    cases EthLib.Serialization.Rlp.encode r.content with
    | error _ => rfl
    | ok content =>
      simp only [Except.toOption]
      have notChecked : Secp256k1Verify.reference
          (Secp256k1Verify.inputOfBytes key.data.toList (keccak256 content).toArray.toList r.signature.data.toList) ≠
          .checked true := by
        intro accepted
        obtain ⟨_, _, allowed, _⟩ := (Secp256k1Verify.valid_iff _).mp accepted
        have low := (Secp256k1Verify.signatureAllowed_iff _ _).mp allowed
        exact (Nat.not_lt_of_ge low.2.2.2.2) high
      simp [verifySignature, notChecked]

end Discv5.ENRDecode
