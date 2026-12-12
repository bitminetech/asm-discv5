import Proofs.Discv5ShellCloseARM64WindowsExecute

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (closed Socket)
open Discv5.ShellClose.Windows (Context Completion Lifecycle ResourceState Step Run Result reference cleanup
  Authority referenceExists Request)

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

theorem refine {targets : ImportTargets} {c : CloseContext} {replies : Replies} {s : State}
    (entry : Entry targets c s) (owner : Nat) (socket : Option Socket) (r : ResourceState)
    (authority : Authority c owner socket r) :
    ∃ trace effects final result r',
      Replay s targets replies s trace effects final ∧ Run owner socket (reference c) r effects result r' ∧
      Returned s final result.context ∧ result.context.Valid ∧ result.status = 0 ∧ effects.length ≤ 2 := by
  obtain ⟨_, final, replay, returned, _, _⟩ := execute (replies := replies) entry
  obtain ⟨r', step⟩ := referenceExists c replies.close.completion replies.cleanup.completion owner socket r authority
  have valid := Discv5.ShellClose.Windows.reference_returns_valid owner socket entry.lifecycle step
  exact ⟨_, _, final, _, r', replay.erase, step, returned, valid⟩

theorem completed {targets : ImportTargets} {c : CloseContext}
    {replies : Replies} {s final : State} {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.pc = continuation s) :
    effects = expectedEffects c replies ∧
      Returned s final (expectedContext c replies) ∧ trace.length ≤ 37 := by
  obtain ⟨otherTrace, otherFinal, complete, returned, length, _⟩ := execute (replies := replies) entry
  obtain ⟨rfl, rfl, rfl⟩ := complete.erase.uniqueAtContinuation entry.distinct returned.pc replay stop
  exact ⟨rfl, returned, length⟩

theorem boundedReturn {targets : ImportTargets} {c : CloseContext} {replies : Replies}
    {s : State} (entry : Entry targets c s) :
    ∃ trace effects final, Replay s targets replies s trace effects final ∧
      final.pc = continuation s ∧ trace.length ≤ 37 ∧
      ∀ otherTrace otherEffects otherFinal, Replay s targets replies s otherTrace otherEffects otherFinal →
        otherFinal.pc = continuation s → otherTrace = trace ∧ otherEffects = effects ∧ otherFinal = final := by
  obtain ⟨trace, final, complete, returned, length, _⟩ := execute (replies := replies) entry
  exact ⟨trace, _, final, complete.erase, returned.pc, length, fun _ _ _ replay stop =>
    replay.uniqueAtContinuation entry.distinct stop complete.erase returned.pc⟩

theorem completedRefinement {targets : ImportTargets} {c : CloseContext}
    {replies : Replies} {s final : State} {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.pc = continuation s)
    (owner : Nat) (socket : Option Socket) (initial : ResourceState)
    (authority : Authority c owner socket initial) :
    ∃ result resources, Run owner socket (reference c) initial effects result resources ∧
      Returned s final result.context ∧ result.context.Valid ∧ result.status = 0 ∧ effects.length ≤ 2 := by
  obtain ⟨otherTrace, otherEffects, otherFinal, result, resources, complete, referenceRun, returned, valid⟩ :=
    refine (replies := replies) entry owner socket initial authority
  obtain ⟨_, rfl, rfl⟩ := complete.uniqueAtContinuation entry.distinct returned.pc replay stop
  exact ⟨result, resources, referenceRun, returned, valid⟩

theorem exactTrace {targets : ImportTargets} {c : Context} {replies : Replies} {s final : State}
    {trace : List Observation} {effects : List (Request × Completion)}
    (entry : Entry targets c s) (replay : Replay s targets replies s trace effects final)
    (stop : final.pc = continuation s) :
    trace = publicExecution s.pc s.sp (context s).base c targets replies.close.completion.result
      replies.cleanup.completion.result := by
  obtain ⟨otherTrace, otherFinal, complete, returned, _, publicTrace⟩ := execute (replies := replies) entry
  have same := replay.uniqueAtContinuation entry.distinct stop complete.erase returned.pc
  exact same.1.trans publicTrace

theorem publicObservations {targets otherTargets : ImportTargets} {c d : Context}
    {replies otherReplies : Replies} {s u final otherFinal : State}
    {trace otherTrace : List Observation} {effects otherEffects : List (Request × Completion)}
    (entry : Entry targets c s) (peerEntry : Entry otherTargets d u)
    (sameInput : SamePublic targets otherTargets c d replies otherReplies s u)
    (left : Replay s targets replies s trace effects final) (leftStop : final.pc = continuation s)
    (right : Replay u otherTargets otherReplies u otherTrace otherEffects otherFinal)
    (rightStop : otherFinal.pc = continuation u) :
    trace = otherTrace ∧ final.readReg64 .x0 = otherFinal.readReg64 .x0 ∧
      (∀ cost : Observation → Nat, (trace.map cost).sum = (otherTrace.map cost).sum) := by
  have l := exactTrace entry left leftStop
  have r := exactTrace peerEntry right rightStop
  rw [sameInput.code, sameInput.stack, sameInput.contextAddress, sameInput.input, sameInput.imports,
    sameInput.closeResult, sameInput.cleanupResult] at l
  have same := l.trans r.symm
  exact ⟨same, (completed entry left leftStop).2.1.status.trans (completed peerEntry right rightStop).2.1.status.symm,
    fun cost => congrArg (fun events => (events.map cost).sum) same⟩

end Discv5.ShellClose.ARM64.Windows
