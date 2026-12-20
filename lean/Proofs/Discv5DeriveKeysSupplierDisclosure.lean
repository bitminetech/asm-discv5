import Proofs.Discv5DeriveKeysDisclosure
import Proofs.Discv5DeriveKeysSupplier
import Proofs.Secp256k1ECDH.Agreement

namespace Discv5.DeriveKeys.Supplier
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.Secp256k1.ECDH (basePoint derive derive_eq)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000
attribute [local irreducible] Crypto.Secp256k1.LiftX.lift

private theorem published (i : Input) :
    status (reference i) = if code (derive i.publicKey i.scalar) = 0 then 0 else 2 := by
  have h := (linked_reference (supplier_ecdh i)).2.1
  rw [Crypto.Secp256k1.ECDH.reference,EthLib.Base.ByteOrder.ofBE_eq_foldl] at h
  exact h

/-- A rejected peer exits before the scalar load. The only case requiring
    equal scalar validity is a successful peer decode on both sides. -/
theorem after_peer {i j : Input} (d : Disclosure i j)
    (accepted : (basePoint i.publicKey).isSome = true) :
    valid i.scalar = valid j.scalar := by
  have e := (published i).symm.trans (d.verdict.trans (published j))
  rw [← d.peer,derive_eq,derive_eq] at e
  cases h : basePoint i.publicKey with
  | none => rw [h] at accepted; contradiction
  | some p =>
    rw [h] at e
    cases l : valid i.scalar <;> cases r : valid j.scalar <;>
      simp [l,r,code] at e ⊢

end Discv5.DeriveKeys.Supplier
