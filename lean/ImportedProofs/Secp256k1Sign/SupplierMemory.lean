import ImportedProofs.Secp256k1Sign.SupplierPublish
import Proofs.X86_64.Memory

namespace Discv5.Imported.Secp256k1Sign.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open Crypto.Secp256k1.Sign (Result)
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

def remap (rc : BitVec 64) := if rc = 4#64 then 2#64 else rc

structure Writes (before after : Arm64.Memory) (dest rc : BitVec 64)
    (answer : Except Secp256k1Error ByteArray) : Prop where
  code : remap rc = BitVec.ofNat 64 (status answer)
  failure : answer.toOption = none → ∀ i : Fin 64,
    after.cells (dest + BitVec.ofNat 64 i.val) = before.cells (dest + BitVec.ofNat 64 i.val)
  success : ∀ b, answer = .ok b → b.size = 64 ∧ ∀ i : Fin b.size,
    after.read8 (dest + BitVec.ofNat 64 i.val) = b[i.val].toBitVec

theorem writes {before after : Arm64.Memory} {dest rc : BitVec 64}
    {answer : Except Secp256k1Error ByteArray} {r : Result}
    (agree : Agrees r answer)
    (code : rc = BitVec.ofNat 64 r.status)
    (failed : r.output = none → ∀ i : Fin 64,
      after.cells (dest + BitVec.ofNat 64 i.val) = before.cells (dest + BitVec.ofNat 64 i.val))
    (length : ∀ b, r.output = some b → b.size = 64)
    (bytes : ∀ b, r.output = some b → ∀ i : Fin b.size,
      after.read8 (dest + BitVec.ofNat 64 i.val) = b[i.val].toBitVec) :
    Writes before after dest rc answer := by
  refine ⟨?_, fun h => failed (agree.2.trans h), ?_⟩
  · rw [code,← agree.1]
    cases r <;> rfl
  · intro b ok
    have h : r.output = some b := agree.2.trans (by rw [ok];rfl)
    exact ⟨length b h,bytes b h⟩

structure IdentityInput (key digest : Vector UInt8 32) (x : IDSign.Input) : Prop where
  keyBytes : key = x.privateKey
  hashBytes : digest = Crypto.Reference.digest x.preimage

theorem IdentityInput.agrees {key digest x} (bound : IdentityInput key digest x) :
    Agrees (Crypto.Secp256k1.Sign.reference key digest) (IDSign.reference x) := by
  rw [bound.keyBytes,bound.hashBytes]
  exact identity x

end Discv5.Imported.Secp256k1Sign.Supplier
