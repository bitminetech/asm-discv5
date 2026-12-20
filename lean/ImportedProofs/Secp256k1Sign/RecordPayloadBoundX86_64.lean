import ImportedProofs.Secp256k1Sign.RecordRunX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


theorem PayloadRun.bound {a auth l x sk initial v trace history}
    (h : PayloadRun a auth l x sk initial v trace history) :
    trace.length ≤ 69 ∧ history.length = x.entries.length ∧
    (history.map RoundEvents.ticks).sum ≤ 246 * x.entries.length := by
  cases h with
  | build _ _ run path _ _ _ _ =>
    exact ⟨run.bound,path.bound.1,path.bound.2⟩

theorem Enclosed.bound {aH g l base state work x sk initial s t r xs ys}
    (h : Enclosed aH g l base state work x sk initial s t r xs ys) :
    xs.length ≤ 67 ∧ ys.length ≤ 237 := by
  refine ⟨h.header.done.bound,?_⟩
  have small := h.small
  have steps := h.body.transfer.steps
  omega

end Discv5.RecordBuild.X86_64
