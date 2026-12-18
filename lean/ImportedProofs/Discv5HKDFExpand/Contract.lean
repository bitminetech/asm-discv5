import ImportedProofs.Discv5HKDFExpand.Reference
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.HKDFExpand

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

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

end Discv5.Imported.HKDFExpand
