import ImportedProofs.Secp256k1Sign.InitPublic
import ImportedProofs.Secp256k1Sign.SupplierNonce
import Proofs.Secp256k1PublicKey.GeneratorBridge
import Proofs.KzgFrFromDigest.Encoding

namespace Discv5.Init.SupplierKey

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported.Secp256k1Sign
open Crypto.Secp256k1.PublicKey
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
attribute [local irreducible] Point.mul EthLib.Cryptography.Secp256k1.Point.mul derive

private theorem generator :
    IDVerify.toGroup Point.generator (by decide +kernel) =
      EthLib.Cryptography.Secp256k1.Point.generator.toPoint := by
  symm
  rw [EthLib.Cryptography.Secp256k1.Point.generator,
    EthLib.Cryptography.Secp256k1.Point.toPoint_affine
      EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator]
  rfl

theorem compressed (k : Fn) :
    (Point.mul k Point.generator).encodeCompressed =
      (EthLib.Cryptography.Secp256k1.Point.mul k EthLib.Cryptography.Secp256k1.Point.generator).encodeCompressed := by
  have same : k.val • IDVerify.toGroup Point.generator (by decide +kernel) =
      (EthLib.Cryptography.Secp256k1.Point.mul k EthLib.Cryptography.Secp256k1.Point.generator).toPoint := by
    rw [generator]
    exact (EthLib.Cryptography.Secp256k1.Point.toPoint_mul k
      EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator).symm
  rw [IDVerify.mul_group k (p := Point.generator) (by decide +kernel),same]
  have ok := EthLib.Cryptography.Secp256k1.Point.isOnCurve_mul k
    EthLib.Cryptography.Secp256k1.Point.isOnCurve_generator
  cases h : EthLib.Cryptography.Secp256k1.Point.mul k
      EthLib.Cryptography.Secp256k1.Point.generator with
  | infinity => rfl
  | affine x y =>
    rw [h] at ok
    rw [EthLib.Cryptography.Secp256k1.Point.toPoint_affine ok]
    change ByteArray.mk (((if y.val % 2 = 0 then 2 else 3 : UInt8) ::
      EthLibIdentity.Cryptography.Secp256k1.toBytesBE 32 x.val).toArray) =
      ByteArray.mk #[if y.val % 2 = 0 then 2 else 3] ++
        ByteArray.mk (EthLib.Base.ByteOrder.toBE 32 x.val).toArray
    have sameX : (EthLib.Base.ByteOrder.toBE 32 x.val).toArray =
        (EthLibIdentity.Cryptography.Secp256k1.toBytesBE 32 x.val).toArray :=
      congrArg ByteArray.data (Supplier.int_octets x.val)
    apply ByteArray.ext
    rw [ByteArray.data_append]
    simp [sameX]

theorem key_value {m : Arm64.Memory} {p : BitVec 64} {a : Config}
    (h : octets m p 32 = a.key.toList) :
    digestValue (digestAt m p) = ofBytesBE a.key.toList := by
  simp only [digestValue,digestAt,Vector.toList_mk,h,Supplier.read]

theorem valid_key (a : Config) :
    valid (ofBytesBE a.key.toList) = a.scalar.isSome := by
  unfold Config.scalar valid
  dsimp only
  change decide (0 < ofBytesBE a.key.toList ∧ ofBytesBE a.key.toList < Fn.modulus) = _
  split <;> simp_all

theorem reference_key (a : Config) :
    (derive (ofBytesBE a.key.toList)).map (fun bytes => ByteArray.mk bytes.toArray) = a.keyResult := by
  rw [derive_eq_ethlib,ethlibDerive,Config.keyResult,Config.scalar]
  by_cases ok : 0 < ofBytesBE a.key.toList ∧ ofBytesBE a.key.toList < Fn.modulus
  · have h : 0 < ofBytesBE a.key.toList ∧ ofBytesBE a.key.toList < EthLib.Cryptography.Secp256k1.Fn.modulus := ok
    rw [dif_pos h,dif_pos ok]
    exact congrArg some (compressed ⟨_,ok.2⟩).symm
  · have h : ¬(0 < ofBytesBE a.key.toList ∧ ofBytesBE a.key.toList < EthLib.Cryptography.Secp256k1.Fn.modulus) := ok
    rw [dif_neg h,dif_neg ok]
    rfl

theorem read_key {m : Arm64.Memory} {p : BitVec 64} {v : Vector UInt8 33}
    (h : ∀ i : Fin 33, m.read8 (p + BitVec.ofNat 64 i.val) = (v.get i).toBitVec) :
    octets m p 33 = v.toList := by
  apply List.ext_getElem
  · simp [octets]
  · intro i fit _
    have inside : i < 33 := by simpa [octets] using fit
    simp [octets,h ⟨i,inside⟩,Vector.get]

end Discv5.Init.SupplierKey
