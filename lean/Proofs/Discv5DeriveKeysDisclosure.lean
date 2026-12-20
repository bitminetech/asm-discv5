import Proofs.Discv5DeriveKeysOutcome
import Proofs.Discv5DeriveKeysOctets

namespace Discv5.DeriveKeys

open Discv5.Imported.Secp256k1PublicKey (validScalar)

/-- The peer encoding is public. Only the wrapper status is released about
    validity. No equality is required for either scalar, challenge or ID list. -/
structure Disclosure (i j : Input) : Prop where
  peer : i.publicKey = j.publicKey
  verdict : status (reference i) = status (reference j)

theorem Disclosure.scalar {i j : Input} (d : Disclosure i j)
    (left : status (reference i) = (if ecdhStatus i = 0 then 0 else 2))
    (right : status (reference j) = (if ecdhStatus j = 0 then 0 else 2))
    (valid : i.lift.isSome = true) : validScalar i.scalar ↔ validScalar j.scalar := by
  have same : i.lift = j.lift := by rw [Input.lift, Input.lift, d.peer]
  have eq := left.symm.trans (d.verdict.trans right)
  rw [ecdhStatus, ecdhStatus, ← same, if_pos valid, if_pos valid] at eq
  by_cases l : validScalar i.scalar <;> by_cases r : validScalar j.scalar <;>
    simp [l, r] at eq ⊢

end Discv5.DeriveKeys
