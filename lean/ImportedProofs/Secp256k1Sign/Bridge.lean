import ImportedProofs.Secp256k1Sign.Round
import ImportedProofs.Secp256k1Sign.Identity

namespace Discv5.IDSign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Discv5.Imported.Secp256k1Sign

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def compute (x : Input) : Except Secp256k1Error ByteArray :=
  if h : x.scalar < Fn.modulus then
    let d : Fn := ⟨x.scalar,h⟩
    if d = 0 then .error .zeroPrivateKey else
      let digest := Crypto.Reference.digest x.preimage
      let e : Fn := Fin.ofNat _ (hashToInt digest)
      encode (normalize (finish (evaluate d e MAX_NONCES (nonceSeed d digest) none)))
  else .error .scalarOutOfRange

theorem compute_eq (x : Input) : compute x = reference x := by
  unfold compute
  split
  · rename_i h
    dsimp only
    split
    · rename_i k
      exact (zero x (congrArg Fin.val k)).symm
    · rename_i nonzero
      rw [evaluate_sign _ _ nonzero,← run_exact,linked_sign]
  · rename_i bad
    exact (invalid x (Nat.le_of_not_gt bad)).symm

/-- The specification admits a fixed sequence of HMAC requests, with
    identical lengths for every nonzero canonical private key. -/
theorem compute_schedule (x : Input) (h : x.scalar < Fn.modulus) (valid : 0 < x.scalar) :
    let d : Fn := ⟨x.scalar,h⟩
    let digest := Crypto.Reference.digest x.preimage
    let e : Fn := Fin.ofNat _ (hashToInt digest)
    ∃ mid, Refresh start (suffix 0 d digest) mid ∧
      Refresh mid (suffix 1 d digest) (nonceSeed d digest) ∧
      Rounds d e MAX_NONCES (nonceSeed d digest) none (lengths MAX_NONCES)
        (evaluate d e MAX_NONCES (nonceSeed d digest) none) ∧
      encode (normalize (finish (evaluate d e MAX_NONCES (nonceSeed d digest) none))) =
        reference x := by
  dsimp only
  let d : Fn := ⟨x.scalar,h⟩
  have nz : d ≠ 0 := fun eq => (Nat.ne_of_gt valid) (congrArg Fin.val eq)
  obtain ⟨mid,p,q⟩ := seed_calls d (Crypto.Reference.digest x.preimage)
  refine ⟨mid,p,q,?_,?_⟩
  · rw [evaluate_scan]
    exact rounds _ _ _ _ _ q.ready
  · rw [evaluate_sign _ _ nz,← run_exact,linked_sign]

end Discv5.IDSign
