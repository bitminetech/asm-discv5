import Reference.Discv5IDSign
import ImportedProofs.Secp256k1Sign.PinnedScan
import Proofs.Discv5IDVerifySHA256

namespace Discv5.IDSign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Networking.Discv5 (idSign)
open Discv5.Imported.Secp256k1Sign (Raw run run_exact)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem linked_digest (input : Input) :
    Crypto.Reference.digest input.preimage = input.digest := by
  have fits : input.preimage.size < 2 ^ 61 := by rw [preimage_size]; decide
  have sha := (EthLibIdentity.Cryptography.Hash.Sha256.hash_eq_spec input.preimage fits).trans
    ((IDVerify.sha256_specs_agree input.preimage).trans (EthLib.Cryptography.Hash.Sha256.hash_eq_spec input.preimage fits).symm)
  rw [Crypto.Reference.digest, if_neg (Nat.not_le_of_lt fits)]
  unfold Input.digest EthLibIdentity.Networking.Discv5.idSignatureHash
  change EthLib.Cryptography.Hash.Sha256.hash32 input.preimage =
    Vector.ofFn (fun i => (EthLibIdentity.Cryptography.Hash.Sha256.hash input.preimage).data[i.val]?.getD 0)
  rw [sha]
  apply Vector.ext
  intro i bound
  simp [EthLib.Cryptography.Hash.Sha256.hash32]

def encode : Raw → Except Secp256k1Error ByteArray
  | .error reason => .error reason
  | .ok (r,s,_) => .ok ⟨(toBytesBE 32 r.val ++ toBytesBE 32 s.val).toArray⟩

theorem linked_sign (x : Input) (h : x.scalar < Fn.modulus) :
    encode (run ⟨x.scalar,h⟩ (Crypto.Reference.digest x.preimage)) = reference x := by
  rw [linked_digest,run_exact,reference,dif_pos h,idSign]
  unfold Input.digest
  cases Ecdsa.sign (⟨x.scalar,h⟩ : Fn)
    (EthLibIdentity.Networking.Discv5.idSignatureHash ⟨x.challenge.toArray⟩ ⟨x.ephemeralKey.toArray⟩ x.destination) with
  | error => rfl
  | ok triple => obtain ⟨r,s,b⟩ := triple; rfl

theorem encode_size {x : Raw} {out : ByteArray} (h : encode x = .ok out) : out.size = 64 := by
  cases x with
  | error => contradiction
  | ok val =>
    obtain ⟨r,s,b⟩ := val
    have size (xs ys : List UInt8) (a : xs.length = 32) (b : ys.length = 32)
        (eq : (Except.ok (⟨(xs ++ ys).toArray⟩ : ByteArray) : Except Secp256k1Error ByteArray) =
          .ok out) : out.size = 64 := by
      rw [← Except.ok.inj eq]
      simp [ByteArray.size,a,b]
    exact size _ _ (length_toBytesBE 32 r.val) (length_toBytesBE 32 s.val) h

theorem signature_size {x : Input} {out : ByteArray} (ok : reference x = .ok out) :
    out.size = 64 := by
  by_cases h : x.scalar < Fn.modulus
  · rw [← linked_sign x h] at ok
    exact encode_size ok
  · rw [invalid x (Nat.le_of_not_gt h)] at ok
    contradiction

end Discv5.IDSign
