import Proofs.Discv5IDVerifyARM64FirstReturn
import Proofs.Discv5IDVerifyARM64Verify

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.Imported

set_option maxRecDepth 12000

private theorem stationary_fetch {Image : Type} {images : Image → Program} {scope : BorrowScope}
    {base : BitVec 64} {layout : LinkLayout} {s t : State} {events : List InstructionObservation} {tick : Nat}
    (run : LinkedSchedule images (Discv5.Hash.ARM64.stationary scope) tick s events t) :
    FetchedTrace (program base layout) s events t := by
  induction run with
  | nil => exact .nil _
  | @step i start final op routine rest allowed live checked fetched tailSafe permits tail ih =>
    change start.status = .Running at live
    change (images routine).fetchMem start.mem start.pc = some op at fetched
    have raw : (program base layout).fetchMem start.mem start.pc = some op := by
      unfold Program.fetchMem at fetched ⊢
      change (if false then none else _) = some op
      simp only [Bool.false_eq_true, if_false]
      split at fetched
      · contradiction
      · exact fetched
    have evaluate : (program base layout).evalInst op start = Crypto.ChaCha20.ARM64.execute op start := by
      change execInstWithSvc (evalSvc noSyscalls) op start = execInstWithSvc noSyscalls op start
      rw [show evalSvc noSyscalls = noSyscalls from by
        funext s
        cases s
        simp [evalSvc, noSyscalls, State.setStatus]]
    exact .cons allowed live raw (evaluate.symm ▸ ih)

set_option maxHeartbeats 2200000 in
theorem verifier_access {s t : State} {events : List InstructionObservation}
    (entry : Verifier.Entry s) (curve : Verifier.CurveConstants s)
    (trace : LinkedExecution (Verifier.images s.pc) s events t) (returns : t.pc = s.readReg64 .lr) :
    (∀ event ∈ events, CallAccess (Secp256k1Verify.ARM64.scope s) (observedAccessEvent event)) ∧
    SystemFrame s t := by
  obtain ⟨scheduled, out, run, _, result, first, access, _, _⟩ :=
    entry.firstReturn curve (Discv5.Hash.ARM64.stationary _) 0 0
  have actual : FetchedTrace (program 0 .unixRunner) s events t := linked_trace trace
  have alternate : FetchedTrace (program 0 .unixRunner) s scheduled out := stationary_fetch run
  have actualFirst := Secp256k1Verify.ARM64.eventsBefore trace entry.continuationUnfetched
  obtain ⟨sameTrace, sameOut⟩ :=
    actual.firstReturn_trace_unique returns actualFirst alternate result.continuation first
  exact ⟨sameTrace.symm ▸ access, sameOut.symm ▸ result.platform⟩

/-- Observation equality for the physical verifier runs follows from the checked
verifier's own public-input relation. -/
theorem verifier_public {s t outA outB : State} {eventsA eventsB : List InstructionObservation}
    (same : Secp256k1Verify.ARM64.WrapperPublic s t)
    (entryA : Verifier.Entry s) (entryB : Verifier.Entry t)
    (curveA : Verifier.CurveConstants s) (curveB : Verifier.CurveConstants t)
    (left : LinkedExecution (Verifier.images s.pc) s eventsA outA)
    (right : LinkedExecution (Verifier.images t.pc) t eventsB outB)
    (returnA : outA.pc = s.readReg64 .lr) (returnB : outB.pc = t.readReg64 .lr) :
    eventsA = eventsB := by
  obtain ⟨seenA, serialA, scheduleA, _, resultA, firstA, _, _, _⟩ :=
    entryA.firstReturn curveA (Discv5.Hash.ARM64.stationary _) 0 0
  obtain ⟨seenB, serialB, scheduleB, _, resultB, firstB, _, _, _⟩ :=
    entryB.firstReturn curveB (Discv5.Hash.ARM64.stationary _) 0 0
  have thisA : FetchedTrace (program 0 .unixRunner) s eventsA outA := linked_trace left
  have thatA : FetchedTrace (program 0 .unixRunner) s seenA serialA := stationary_fetch scheduleA
  have thisB : FetchedTrace (program 0 .unixRunner) t eventsB outB := linked_trace right
  have thatB : FetchedTrace (program 0 .unixRunner) t seenB serialB := stationary_fetch scheduleB
  have equalA := thisA.firstReturn_trace_unique returnA
    (Secp256k1Verify.ARM64.eventsBefore left entryA.continuationUnfetched)
    thatA resultA.continuation firstA
  have equalB := thisB.firstReturn_trace_unique returnB
    (Secp256k1Verify.ARM64.eventsBefore right entryB.continuationUnfetched)
    thatB resultB.continuation firstB
  exact equalA.1.trans ((same.scheduled_trace entryA entryB curveA curveB scheduleA scheduleB
    resultA.continuation resultB.continuation).trans equalB.1.symm)

end Discv5.IDVerify.ARM64
