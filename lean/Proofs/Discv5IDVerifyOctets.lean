import ImportedProofs.Secp256k1Verify.Reference
import Proofs.KzgFrFromDigest.Encoding

namespace Discv5.IDVerify

open Discv5.Imported
open Crypto.Kzg.FrFromDigest (digestWords digest_words_value digestAt digestValue)
open AES128GHASH.RV64 (octets)

theorem octets_take (m : Arm64.Memory) (p : BitVec 64) (n k : Nat) (fit : k ≤ n) :
    (octets m p n).take k = octets m p k := by
  apply List.ext_getElem
  · simp [octets, Nat.min_eq_left fit]
  · intro i hi hj
    simp [octets]

theorem octets_drop (m : Arm64.Memory) (p : BitVec 64) (n k : Nat) :
    (octets m p n).drop k = octets m (p + BitVec.ofNat 64 k) (n - k) := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi hj
    simp [octets, BitVec.ofNat_add, BitVec.add_assoc]

theorem octets_head (m : Arm64.Memory) (p : BitVec 64) (n : Nat) :
    ((octets m p (n + 1)).headD 0).toNat = (m.read8 p).toNat := by
  have head (xs : List UInt8) : xs.headD 0 = xs[0]?.getD 0 := by cases xs <;> rfl
  rw [head]
  simp [octets]

theorem readBigEndian_words (m : Arm64.Memory) (p : BitVec 64) :
    Secp256k1Verify.readBigEndian (octets m p 32) = (digestWords m p).value := by
  rw [digest_words_value]
  simp [digestValue, digestAt, EthLib.Base.ByteOrder.ofBE_eq_foldl, Secp256k1Verify.readBigEndian]

end Discv5.IDVerify
