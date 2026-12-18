import Proofs.Discv5DeriveKeysX86_64TransferRun

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

structure Success (h : Resources layout s a) (t : Cpu) where
  scalarOK : ecdhStatus (inputs s) = 0
  afterSalt : Cpu
  saltEvents : List Discv5.Copy.X86_64.Observation
  saltMove : Transfer layout .salt s (statusRoute t) afterSalt a saltEvents
  extractReady : ExtractReady s afterSalt (Setup.extract.prepare afterSalt) (shared s t)
  afterExtract : Cpu
  extractEvents : List Crypto.X86_64.Event
  extractRun : Extraction ((extractReady.dispatch h.geometry layout).invocation
    h.geometry h.grants h.hash.toHashImage h.extractLink) afterExtract extractEvents
  derived : Extracted s afterExtract (shared s t)
  afterLabel : Cpu
  labelEvents : List Discv5.Copy.X86_64.Observation
  labelMove : Transfer layout .label s afterExtract afterLabel a labelEvents
  afterIDs : Cpu
  idEvents : List Discv5.Copy.X86_64.Observation
  idMove : Transfer layout .ids s afterLabel afterIDs a idEvents
  expandReady : ExpandReady s afterIDs (Setup.expand.prepare afterIDs) (shared s t)
  final : Cpu
  expandEvents : List Crypto.X86_64.Event
  expandRun : Expansion ((expandReady.dispatch h.geometry layout).invocation
    h.geometry h.grants h.hash h.expandLink) final expandEvents
  count : expandEvents.length ≤ Crypto.HKDFSHA256.X86_64.expandStepBound 32 90
  active : Active s final
  published : Published final (written final)
  leaving : ReadyToLeave s (successTail final)
  completed : Completed s (execute leave (successTail final))

variable {t : Cpu} {events : List Crypto.X86_64.Event}

theorem Resources.success (h : Resources layout s a)
    (call : AtReturn layout s t a events) (ok : ecdhStatus (inputs s) = 0) :
    Nonempty (Success h t) := by
  obtain ⟨active, pc, _⟩ := h.toAdmitted.accept call ok h.direction
  obtain ⟨salted, saltEvents, saltMove⟩ :=
    h.transfer active .salt pc (fun eq => by contradiction)
  have extractReady := h.toAdmitted.extract call ok saltMove.moved h.direction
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
    (expandSite.invocation h.geometry h.grants h.hash h.expandLink)
  obtain ⟨bound, returned, published, leaving, complete⟩ :=
    expandSite.complete h.geometry h.grants h.hash h.expandLink
      h.toAdmitted h.skip expandReady.answer expandRun
  exact ⟨⟨ok, salted, saltEvents, saltMove, extractReady, keyed, extractEvents, extractRun,
    derived, labeled, labelEvents, labelMove, combined, idEvents, idMove, expandReady,
    out, expandEvents, expandRun, bound, returned, published, leaving, complete⟩⟩

inductive Route (h : Resources layout s a) (t out : Cpu) : Type where
  | reject (bad : ecdhStatus (inputs s) ≠ 0) (leave : ReadyToLeave s (statusRoute t))
      (done : Completed s (rejection t)) (eq : out = rejection t)
  | publish (path : Success h t) (eq : out = execute leave (successTail path.final))

structure Sequence (h : Resources layout s a) (out : Cpu) where
  returned : Cpu
  ecdhEvents : List Crypto.X86_64.Event
  ecdh : AtReturn layout s returned a ecdhEvents
  route : Route h returned out

theorem Sequence.completed {h : Resources layout s a} (run : Sequence h u) : Completed s u := by
  cases run.route with
  | reject _ _ done eq => exact eq.symm ▸ done
  | publish path eq => exact eq.symm ▸ path.completed

theorem Resources.sequence (h : Resources layout s a) :
    ∃ out, Nonempty (Sequence h out) := by
  obtain ⟨t, trace, call⟩ := h.toAdmitted.invoke
  by_cases ok : ecdhStatus (inputs s) = 0
  · obtain ⟨path⟩ := h.success call ok
    exact ⟨_, ⟨⟨t, trace, call, .publish path rfl⟩⟩⟩
  · obtain ⟨ready, done⟩ := h.toAdmitted.reject call ok
    exact ⟨_, ⟨⟨t, trace, call, .reject ok ready done rfl⟩⟩⟩

end Discv5.DeriveKeys.X86_64
