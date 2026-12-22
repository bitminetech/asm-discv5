import ImportedProofs.Discv5ENRDecode.ARM64LinkedExpand
import ImportedProofs.Discv5ENRDecode.ARM64VerifyPublication

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 8192

open Check (Returned entryInput)
open Discv5.IDVerify.Supplier.ARM64 (images)
open Crypto.Secp256k1.Verify.ARM64 (privateStack resultBuffer stepBound)

/-- Link the verifier replay to the actual ENR binary using the original state.
The verdict load is granted by the verifier's observed publication. -/
theorem runLinkedVerifyReplay {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (atCall : s.pc = target .verify)
    (loan : Check.Loan s)
    (rawRead : s.mem.allPerm (fun p => p.r) (s.readReg64 .x3) 8 = true)
    (continuation : ∀ r,
      (images s.pc r).fetch (s.readReg64 .lr) = none) :
    ∃ events out, Steps (program base target) s out ∧
      LinkedExecution (images (target .verify)) s events out ∧
      events.length ≤ stepBound ∧
      Returned s out (Discv5.Imported.Secp256k1Verify.reference (entryInput s)) ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (out.readReg64 .x0 = 0 → out.mem.canRead (s.readReg64 .x3) 8 = true) := by
  obtain ⟨events, out, linked, bound, result, read⟩ :=
    replayVerifier loan rawRead
  exact ⟨events, out, replayCrypto linked base target, atCall ▸ linked, bound, result,
    cryptoBeforeReturn linked continuation, read⟩


end Discv5.ENRDecode.ARM64
