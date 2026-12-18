import Proofs.Discv5DeriveKeysARM64TransferRun

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure Success (h : Resources layout s) (t : State) where
  scalarOK : ecdhStatus (inputs s) = 0
  afterSalt : State
  saltEvents : List Discv5.Copy.ARM64.Observation
  saltMove : Transfer layout .salt s (statusRoute t) afterSalt saltEvents
  extractReady : ExtractReady s afterSalt (Setup.extract.prepare afterSalt) (shared s t)
  afterExtract : State
  extractEvents : List Crypto.ARM64.Imported.InstructionObservation
  extractRun : Extraction ((extractReady.dispatch h.geometry layout).invocation
    h.geometry h.grants h.hash.toHashImage) afterExtract extractEvents
  derived : Extracted s afterExtract (shared s t)
  afterLabel : State
  labelEvents : List Discv5.Copy.ARM64.Observation
  labelMove : Transfer layout .label s afterExtract afterLabel labelEvents
  afterIDs : State
  idEvents : List Discv5.Copy.ARM64.Observation
  idMove : Transfer layout .ids s afterLabel afterIDs idEvents
  expandReady : ExpandReady s afterIDs (Setup.expand.prepare afterIDs) (shared s t)
  final : State
  expandEvents : List Crypto.ARM64.Imported.InstructionObservation
  expandRun : Expansion ((expandReady.dispatch h.geometry layout).invocation
    h.geometry h.grants h.hash) final expandEvents
  count : expandEvents.length ≤ Crypto.HKDFSHA256.ARM64.expandStepBound 32 90
  active : Active s final
  published : Published final (written final)
  leaving : ReadyToLeave s (successTail final)
  completed : Completed s (runDecoded leave (successTail final))

variable {t : State} {events : List Crypto.ARM64.Imported.InstructionObservation}

theorem Resources.success (h : Resources layout s)
    (call : AtReturn layout s t events) (ok : ecdhStatus (inputs s) = 0) :
    Nonempty (Success h t) := by
  obtain ⟨active, pc, _⟩ := h.toAdmitted.accept call ok
  obtain ⟨salted, saltEvents, saltMove⟩ :=
    h.transfer active .salt pc (fun eq => by contradiction)
  have extractReady := h.toAdmitted.extract call ok saltMove.moved
  have extractSite := extractReady.dispatch h.geometry layout
  obtain ⟨keyed, extractEvents, extractRun, derived⟩ :=
    extractSite.invoke h.geometry h.grants h.hash.toHashImage extractReady.length extractReady.answer
  obtain ⟨labeled, labelEvents, labelMove⟩ :=
    h.transfer derived.active .label derived.pc (fun eq => by contradiction)
  obtain ⟨combined, idEvents, idMove⟩ :=
    h.transfer labelMove.moved.done.active .ids labelMove.moved.done.pc labelMove.moved.done.next
  have expandReady := derived.expand h.toAdmitted labelMove.moved idMove.moved
  have expandSite := expandReady.dispatch h.geometry layout
  obtain ⟨out, expandEvents, expandRun⟩ := expand_execution
    (expandSite.invocation h.geometry h.grants h.hash)
  obtain ⟨bound, returned, published, leaving, complete⟩ :=
    expandSite.complete h.geometry h.grants h.hash
      h.toAdmitted expandReady.answer expandRun
  exact ⟨⟨ok, salted, saltEvents, saltMove, extractReady, keyed, extractEvents, extractRun,
    derived, labeled, labelEvents, labelMove, combined, idEvents, idMove, expandReady,
    out, expandEvents, expandRun, bound, returned, published, leaving, complete⟩⟩

inductive Route (h : Resources layout s) (t out : State) : Type where
  | reject (bad : ecdhStatus (inputs s) ≠ 0) (leave : ReadyToLeave s (statusRoute t))
      (done : Completed s (rejection t)) (eq : out = rejection t)
  | publish (path : Success h t) (eq : out = runDecoded leave (successTail path.final))

structure Sequence (h : Resources layout s) (out : State) where
  returned : State
  ecdhEvents : List Crypto.ARM64.Imported.InstructionObservation
  ecdh : AtReturn layout s returned ecdhEvents
  route : Route h returned out

theorem Sequence.completed {h : Resources layout s} (run : Sequence h u) : Completed s u := by
  cases run.route with
  | reject _ _ done eq => exact eq.symm ▸ done
  | publish path eq => exact eq.symm ▸ path.completed

theorem Resources.sequence (h : Resources layout s) :
    ∃ out, Nonempty (Sequence h out) := by
  obtain ⟨t, trace, call⟩ := h.toAdmitted.invoke
  by_cases ok : ecdhStatus (inputs s) = 0
  · obtain ⟨path⟩ := h.success call ok
    exact ⟨_, ⟨⟨t, trace, call, .publish path rfl⟩⟩⟩
  · obtain ⟨ready, done⟩ := h.toAdmitted.reject call ok
    exact ⟨_, ⟨⟨t, trace, call, .reject ok ready done rfl⟩⟩⟩

end Discv5.DeriveKeys.ARM64
