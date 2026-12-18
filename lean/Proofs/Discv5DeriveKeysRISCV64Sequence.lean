import Proofs.Discv5DeriveKeysRISCV64TransferRun

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure Success (h : Resources layout s) (t : CPU) where
  scalarOK : ecdhStatus (inputs s) = 0
  afterSalt : CPU
  saltEvents : List Discv5.Copy.RISCV64.Access
  saltMove : Transfer layout .salt s (statusRoute t) afterSalt saltEvents
  extractReady : ExtractReady s afterSalt (Setup.extract.prepare afterSalt) (shared s t)
  afterExtract : CPU
  extractEvents : List (List Crypto.RISCV64.Access)
  extractRun : Extraction ((extractReady.dispatch h.geometry layout).invocation
    h.geometry h.grants h.hash.toHashImage h.extractLink) afterExtract extractEvents
  derived : Extracted s afterExtract (shared s t)
  afterLabel : CPU
  labelEvents : List Discv5.Copy.RISCV64.Access
  labelMove : Transfer layout .label s afterExtract afterLabel labelEvents
  afterIDs : CPU
  idEvents : List Discv5.Copy.RISCV64.Access
  idMove : Transfer layout .ids s afterLabel afterIDs idEvents
  expandReady : ExpandReady s afterIDs (Setup.expand.prepare afterIDs) (shared s t)
  final : CPU
  expandEvents : List (List Crypto.RISCV64.Access)
  expandRun : Expansion ((expandReady.dispatch h.geometry layout).invocation
    h.geometry h.grants h.hash h.expandLink) final expandEvents
  count : expandEvents.length ≤ Crypto.HKDFSHA256.RISCV64.expandStepBound 32 90
  active : Active s final
  published : Published final (written final)
  leaving : ReadyToLeave s (successTail final)
  completed : Completed s (exitState (successTail final))

variable {t : CPU} {events : List (List Crypto.RISCV64.Access)}

theorem Resources.success (h : Resources layout s)
    (call : AtReturn layout s t events) (ok : ecdhStatus (inputs s) = 0) :
    Nonempty (Success h t) := by
  obtain ⟨active, pc, _⟩ := h.toAdmitted.accept call ok
  obtain ⟨salted, saltEvents, saltMove⟩ :=
    h.transfer active .salt pc (fun eq => by contradiction)
  have extractReady := h.toAdmitted.extract call ok saltMove.moved
  have extractSite := extractReady.dispatch h.geometry layout
  obtain ⟨keyed, extractEvents, extractRun, derived⟩ :=
    extractSite.invoke h.geometry h.grants h.hash.toHashImage h.extractLink extractReady.length extractReady.answer
  obtain ⟨labeled, labelEvents, labelMove⟩ :=
    h.transfer derived.active .label derived.pc (fun eq => by contradiction)
  obtain ⟨combined, idEvents, idMove⟩ :=
    h.transfer labelMove.moved.done.active .ids labelMove.moved.done.pc labelMove.moved.done.next
  have expandReady := derived.expand h.toAdmitted labelMove.moved idMove.moved
  have expandSite := expandReady.dispatch h.geometry layout
  obtain ⟨out, expandEvents, expandRun⟩ := expand_execution
    (expandSite.call h.geometry h.grants h.hash h.expandLink)
  obtain ⟨bound, returned, published, leaving, complete⟩ :=
    expandSite.complete h.geometry h.grants h.hash h.expandLink
      h.toAdmitted expandReady.answer expandRun
  exact ⟨⟨ok, salted, saltEvents, saltMove, extractReady, keyed, extractEvents, extractRun,
    derived, labeled, labelEvents, labelMove, combined, idEvents, idMove, expandReady,
    out, expandEvents, expandRun, bound, returned, published, leaving, complete⟩⟩

inductive Route (h : Resources layout s) (t out : CPU) : Type where
  | reject (bad : ecdhStatus (inputs s) ≠ 0) (leave : ReadyToLeave s (statusRoute t))
      (done : Completed s (rejection t)) (eq : out = rejection t)
  | publish (path : Success h t) (eq : out = exitState (successTail path.final))

structure Sequence (h : Resources layout s) (out : CPU) where
  returned : CPU
  ecdhEvents : List (List Crypto.RISCV64.Access)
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

end Discv5.DeriveKeys.RISCV64
