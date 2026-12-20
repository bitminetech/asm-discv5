import ImportedProofs.Secp256k1Sign.RecordLoop

namespace Discv5.RecordBuild
open Discv5.Imported.Secp256k1Sign.Supplier
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE Secp256k1Error)
open Crypto.Kzg.FrFromDigest (digestAt)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
attribute [local irreducible] Crypto.Secp256k1.Sign.reference digest signRecord

/-- The signature buffer belongs to the wrapper, including when the second
    length test suppresses publication. Out-of-range secret keys are handled
    before field conversion. -/
def signature (x : Input) (key : Vector UInt8 32) : Except Secp256k1Error ByteArray :=
  if h : ofBytesBE key.toList < Fn.modulus then signRecord x ⟨ofBytesBE key.toList,h⟩
  else .error .scalarOutOfRange

theorem signature_agrees (x : Input) (key : Vector UInt8 32) :
    Agrees (Crypto.Secp256k1.Sign.reference key (digest x)) (signature x key) := by
  unfold signature
  split
  · exact record _ _ _
  · rename_i bad
    rw [out_of_range _ _ (Nat.le_of_not_gt bad)]
    exact ⟨rfl,rfl⟩

structure Ready (x : Input) (key : Vector UInt8 32)
    (m : Arm64.Memory) (sk hash : BitVec 64) : Prop where
  fits : (payload x).length ≤ 233
  secret : octets m sk 32 = key.toList
  hashed : octets m hash 32 = (digest x).toList

variable {x y : Input} {a b : Vector UInt8 32} {m n : Arm64.Memory} {sk hash sk' hash' : BitVec 64}

theorem Ready.agrees (r : Ready x a m sk hash) :
    Agrees (Crypto.Secp256k1.Sign.reference (digestAt m sk) (digestAt m hash)) (signature x a) := by
  rw [scalar_bytes r.secret,scalar_bytes r.hashed]
  exact signature_agrees x a

theorem Ready.publishes (r : Ready x a m sk hash) :
    publish x (Crypto.Secp256k1.Sign.reference (digestAt m sk) (digestAt m hash)) = reference x a := by
  rw [scalar_bytes r.secret,scalar_bytes r.hashed]
  exact reference_eq x a

theorem Ready.public (p : Ready x a m sk hash) (q : Ready y b n sk' hash')
    (release : (reference x a).1 = (reference y b).1) :
    (Crypto.Secp256k1.Sign.reference (digestAt m sk) (digestAt m hash)).status =
      (Crypto.Secp256k1.Sign.reference (digestAt n sk') (digestAt n hash')).status := by
  apply record_status p.fits q.fits
  rw [p.publishes,q.publishes,release]

theorem Ready.remapped (p : Ready x a m sk hash) (q : Ready y b n sk' hash')
    (release : (reference x a).1 = (reference y b).1) :
    status (signature x a) = status (signature y b) := by
  rw [← p.agrees.1,← q.agrees.1,localStatus,localStatus,p.public q release]

end Discv5.RecordBuild
