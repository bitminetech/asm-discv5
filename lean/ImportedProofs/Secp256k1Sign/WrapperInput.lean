import ImportedProofs.Secp256k1Sign.SupplierMemory
import Proofs.KzgFrFromDigest.Encoding

namespace Discv5.Imported.Secp256k1Sign.Supplier
open Crypto.Secp256k1.Sign (Result)
open Crypto.Kzg.FrFromDigest (digestAt)
open AES128GHASH.RV64 (octets)
open Discv5.RecordBuild (Input payload)

set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
attribute [local irreducible] Crypto.Secp256k1.Sign.reference IDSign.reference

theorem scalar_bytes {m : Arm64.Memory} {addr : BitVec 64} {v : Vector UInt8 32}
    (read : octets m addr 32 = v.toList) : digestAt m addr = v := by
  apply Vector.toList_inj.mp
  simpa only [digestAt,Vector.toList,List.toList_toArray] using read

structure AtSigner (m : Arm64.Memory) (key hash : BitVec 64) (i : IDSign.Input) : Prop where
  privateKey : octets m key 32 = i.privateKey.toList
  digest : octets m hash 32 = (Crypto.Reference.digest i.preimage).toList

theorem AtSigner.bound {m k p i} (a : AtSigner m k p i) :
    IdentityInput (digestAt m k) (digestAt m p) i :=
  ⟨scalar_bytes a.privateKey, scalar_bytes a.digest⟩

theorem status_injective {a b : Result} (h : localStatus a = localStatus b) :
    a.status = b.status := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem signer_status {m n k p q r x y}
    (left : AtSigner m k p x) (right : AtSigner n q r y)
    (released : status (IDSign.reference x) = status (IDSign.reference y)) :
    (Crypto.Secp256k1.Sign.reference (digestAt m k) (digestAt m p)).status =
      (Crypto.Secp256k1.Sign.reference (digestAt n q) (digestAt n r)).status :=
  status_injective (left.bound.agrees.1.trans (released.trans right.bound.agrees.1.symm))

/-- At a reached record signing call, the eventual record status determines
    the cryptographic status, even when the signed encoding exceeds 300 bytes. -/
def decodePublication (rc : Nat) : Nat :=
  if rc = 4 then 0 else if rc = 2 then 4 else rc

theorem recover_status (x : Input) (r : Result) (reached : (payload x).length ≤ 233) :
    decodePublication (publish x r).1 = r.status := by
  rw [publish,if_neg (Nat.not_lt.mpr reached)]
  cases r with
  | invalidKey | noNonce | unrecoverable => rfl
  | signature a b =>
    simp only [Result.output]
    split <;> rfl

theorem record_status {x y : Input} {a b : Result}
    (left : (payload x).length ≤ 233) (right : (payload y).length ≤ 233)
    (released : (publish x a).1 = (publish y b).1) : a.status = b.status :=
  (recover_status x a left).symm.trans
    ((congrArg decodePublication released).trans (recover_status y b right))

end Discv5.Imported.Secp256k1Sign.Supplier
