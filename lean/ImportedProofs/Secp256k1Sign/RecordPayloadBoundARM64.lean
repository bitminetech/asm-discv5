import ImportedProofs.Secp256k1Sign.RecordRunARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


theorem PayloadRun.bound {l x sk initial v trace history}
    (h : PayloadRun l x sk initial v trace history) :
    trace.length ≤ 45 ∧ history.length = x.entries.length ∧
    (history.map RoundEvents.ticks).sum ≤ 511 * x.entries.length := by
  cases h with
  | build _ _ run path _ _ _ _ =>
    exact ⟨run.bound,path.bound.1,path.bound.2⟩

theorem Enclosed.bound {l base state work x sk initial s t r xs ys}
    (h : Enclosed l base state work x sk initial s t r xs ys) :
    xs.length ≤ 45 ∧ ys.length ≤ 1169 := by
  refine ⟨h.header.done.bound,?_⟩
  have small := h.small
  have steps := h.body.transfer.steps
  omega

end Discv5.RecordBuild.ARM64
