import ImportedProofs.Discv5ENRDecode.Reference
import ImportedProofs.Secp256k1Sign.InitSupplierPoint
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

open Crypto.Secp256k1.LiftX (xValue)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl)
open Discv5.ENRDecode (decompressKey)

attribute [local irreducible] liftX

theorem point_reference (key : Vector UInt8 33) :
    (Crypto.Secp256k1.Decompress.reference key).map Vector.toList =
      decompressKey key.toList := by
  have tag : key.toList.headD 0 = key[0] := by
    have atZero : key.toList[0]'(by simp) = key[0] := by simp
    rw [← atZero]
    have head (xs : List UInt8) (h : 0 < xs.length) : xs.headD 0 = xs[0] := by
      cases xs with
      | nil => cases h
      | cons => rfl
    exact head _ _
  have coord : Secp256k1Decompress.readCoordinate key.toList.tail = xValue key := by
    rw [xValue,List.drop_one,ofBE_eq_foldl]
    rfl
  rw [decompressKey,Secp256k1Decompress.reference,tag,coord]
  cases h : liftX key[0].toNat (xValue key) with
  | some p =>
    obtain ⟨v,ok,bytes⟩ := Discv5.Init.SupplierPoint.decoded key p h
    rw [ok,Option.map_some,Option.map_some]
    exact congrArg some bytes
  | none =>
    let i : Input := ⟨key,Vector.replicate 63 0,Vector.replicate 1064 0,Vector.replicate 32 0⟩
    have pk := decoded_key i
    change (EthLib.Cryptography.Secp256k1.Point.decode ⟨key.toArray⟩).toOption.map convert =
      i.decodedKey.toOption at pk
    have view := import_decoded i
    change i.decodedKey.toOption.map affine =
      (liftX (key.toList.headD 0).toNat (Secp256k1Decompress.readCoordinate key.toList.tail)).map liftedAffine at view
    rw [← pk,tag,coord,h] at view
    rw [Crypto.Secp256k1.Decompress.reference]
    cases k : EthLib.Cryptography.Secp256k1.Point.decode ⟨key.toArray⟩ with
    | error e => rfl
    | ok q => rw [k] at view; cases view

end Discv5.IDVerify.Supplier
