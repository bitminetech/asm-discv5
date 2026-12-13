import ImportedProofs.Secp256k1PublicKey.Reference
import Proofs.KzgFrFromDigest.Encoding

namespace Discv5.Imported.Secp256k1PublicKey

open Crypto.Kzg.FrFromDigest (digestAt digestValue digestWords digest_words_value)
open AES128GHASH.RV64 (octets)
open EthLib.Base.ByteOrder (ofBE_eq_foldl)

def privateBytesAt (m : Arm64.Memory) (p : BitVec 64) (i : Fin 32) : UInt8 :=
  UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))

theorem private_bytes_eq (m : Arm64.Memory) (p : BitVec 64) :
    List.ofFn (privateBytesAt m p) = octets m p 32 := by
  apply List.ext_getElem
  · simp [octets]
  · intro n h₁ h₂
    simp only [privateBytesAt, octets, List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem decode_private_at (m : Arm64.Memory) (p : BitVec 64) :
    (digestWords m p).value = decodePrivate (privateBytesAt m p) := by
  rw [digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk, decodePrivate,
    private_bytes_eq, ofBE_eq_foldl]

end Discv5.Imported.Secp256k1PublicKey
