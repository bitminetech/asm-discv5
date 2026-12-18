import ImportedProofs.Discv5HKDFExtract.Reference
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.HKDFExtract

open Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open EthLib.Cryptography.Hash

/-- The protocol evidence added to an assembly-width result. Scratch layout,
frame, ABI and trace obligations remain in the native specification. -/
structure Output (salt ikm : ByteList) (capacity : Nat) (status : BitVec 64)
    (prk : Vector (BitVec 8) 32) : Prop where
  success : hmacScratchRequired ikm ≤ capacity →
    status = 0#64 ∧ packedOutput prk = Hkdf.extract salt.bytes ikm.bytes
  short : capacity < hmacScratchRequired ikm → status = 1#64

theorem output_from_native (salt ikm : ByteList) (capacity : Nat) (status : BitVec 64)
    (prk : Vector (BitVec 8) 32)
    (statusEq : status = BitVec.ofNat 64 (hkdfExtract salt ikm capacity).status)
    (prkEq : hmacScratchRequired ikm ≤ capacity →
      prk = (Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec) :
    Output salt ikm capacity status prk where
  success room := by
    rw [statusEq, status_success _ _ _ room, prkEq room, packedOutput_hmac]
    exact ⟨rfl, rfl⟩
  short small := by
    rw [statusEq, status_short _ _ _ small]

/-- Strengthen the return evidence without altering execution, scheduling, rights,
public observations, timing profiles, or the instruction budget. -/
def withOutput (native : BorrowedNative)
    (post : {base : Address} → native.Call base → native.State → Prop) :
    BorrowedNative :=
  { native with result := fun c s => native.result c s ∧ post c s }

theorem withOutput_equal (native : BorrowedNative)
    (post : {base : Address} → native.Call base → native.State → Prop)
    (checked : Stateless.Equal native.requirements)
    (strengthen : ∀ {base : Address} (c : native.Call base) out, native.result c out → post c out) :
    Stateless.Equal (withOutput native post).requirements where
  referenceAndSafety := by
    intro base c env
    obtain ⟨out, events, run, budget, result, access⟩ := checked.referenceAndSafety c env
    exact ⟨out, events, run, budget, ⟨result, strengthen c out result⟩, access⟩
  concurrentExecution := by
    intro base c env
    obtain ⟨out, events, run, result, safe⟩ := checked.concurrentExecution c env
    exact ⟨out, events, run, ⟨result, strengthen c out result⟩, safe⟩
  publicControlAndAddresses := checked.publicControlAndAddresses
  permittedDisclosures := by
    intro base c env
    obtain ⟨out, events, run, result⟩ := checked.permittedDisclosures c env
    exact ⟨out, events, run, result, strengthen c out result⟩
  instructionTiming := checked.instructionTiming
  leafAndEffects := checked.leafAndEffects

end Discv5.Imported.HKDFExtract
