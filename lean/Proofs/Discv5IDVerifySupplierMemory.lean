import Proofs.Discv5IDVerifySupplier
import Proofs.Discv5IDVerifyOctets
import Proofs.Secp256k1Verify.Answer
import Proofs.Secp256k1LiftX.ByteView

namespace Discv5.IDVerify.Supplier
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1
open AES128GHASH.RV64 (octets)
open Imported.Secp256k1Verify (Result)
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
attribute [local irreducible] reference Verify.reference

abbrev Word := BitVec 64

structure Reads (m : Arm64.Memory) (key msg sig : Word) (i : Input) : Prop where
  publicKey : octets m key 33 = i.publicKey.toList
  digest : octets m msg 32 = i.digest.toList
  signature : octets m sig 64 = i.signature.data.toList

theorem Reads.result_eq {m key msg sig i} (h : Reads m key msg sig i) :
    result (Verify.reference (LiftX.bytesAt m key) (digestAt m msg)
      (digestAt m sig ++ digestAt m (sig + 32#64))) = reference i := by
  have keyEq : LiftX.bytesAt m key = i.publicKey := by
    apply Vector.toList_inj.mp
    simpa only [LiftX.bytesAt, Vector.toList, List.toList_toArray] using h.publicKey
  have digestEq : digestAt m msg = i.digest := by
    apply Vector.toList_inj.mp
    simpa only [digestAt, Vector.toList, List.toList_toArray] using h.digest
  have signatureEq : digestAt m sig ++ digestAt m (sig + 32#64) = Supplier.signature i := by
    apply Vector.toList_inj.mp
    rw [Vector.toList_append]
    have both := List.take_append_drop 32 (octets m sig 64)
    rw [octets_take _ _ _ _ (by decide),octets_drop,h.signature] at both
    simpa only [digestAt,Supplier.signature,Vector.toList,List.toList_toArray] using both
  rw [keyEq,digestEq,signatureEq,supplier_verify]

structure Writes (before after : Arm64.Memory) (dst rc : Word) (i : Input) : Prop where
  code : rc = BitVec.ofNat 64 (reference i).status
  failure : reference i = .invalidKey → ∀ j : Fin 8,
    after.cells (dst + BitVec.ofNat 64 j.val) = before.cells (dst + BitVec.ofNat 64 j.val)
  success : ∀ b, reference i = .checked b → after.read64 dst = (if b then 1 else 0)

theorem writes {m n : Arm64.Memory} {dst rc : Word} {i : Input} {r : Option Bool}
    (agree : result r = reference i) (code : rc = Verify.status r)
    (failed : r = none → ∀ j : Fin 8,
      n.cells (dst + BitVec.ofNat 64 j.val) = m.cells (dst + BitVec.ofNat 64 j.val))
    (checked : ∀ b, r = some b → n.read64 dst = Sign.bit64 b) :
    Writes m n dst rc i := by
  constructor
  · rw [code,← agree]
    cases r <;> rfl
  · intro bad
    apply failed
    rw [bad] at agree
    cases r with
    | none => rfl
    | some => cases agree
  · intro b answer
    apply checked
    rw [answer] at agree
    cases r with
    | none => cases agree
    | some => cases agree; rfl

end Discv5.IDVerify.Supplier
