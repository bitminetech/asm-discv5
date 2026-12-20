import Proofs.Discv5IDVerifySupplierMemory

namespace Discv5.IDVerify.Supplier
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.LiftX (bytesAt)
open AES128GHASH.RV64 (octets)

theorem Reads.same {m n key msg sig key' msg' sig' i j}
    (a : Reads m key msg sig i) (b : Reads n key' msg' sig' j)
    (k : i.publicKey = j.publicKey) (d : i.digest = j.digest)
    (s : i.signature = j.signature) :
    bytesAt m key = bytesAt n key' ∧ digestAt m msg = digestAt n msg' ∧
    digestAt m sig = digestAt n sig' ∧
    digestAt m (sig + 32#64) = digestAt n (sig' + 32#64) := by
  have same : octets m sig 64 = octets n sig' 64 := by rw [a.signature,b.signature,s]
  have first := congrArg (List.take 32) same
  have last := congrArg (List.drop 32) same
  rw [octets_take _ _ _ _ (by decide),octets_take _ _ _ _ (by decide)] at first
  rw [octets_drop,octets_drop] at last
  refine ⟨?_,?_,?_,?_⟩
  · simp only [bytesAt,a.publicKey,b.publicKey,k]
  · simp only [digestAt,a.digest,b.digest,d]
  · simp only [digestAt,first]
  · change octets m (sig + 32#64) 32 = octets n (sig' + 32#64) 32 at last
    simp only [digestAt,last]

end Discv5.IDVerify.Supplier
