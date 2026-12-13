import ImportedProofs.Secp256k1Verify.ARM64.Scheduled

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (Instr Program State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (BorrowScope CallAccess)

private theorem fetched_operation_unique {a b : Program} {s : State} {p q : Instr}
    (one : a.fetchMem s.mem s.pc = some p) (two : b.fetchMem s.mem s.pc = some q) :
    p = q := by
  unfold Program.fetchMem at one two
  split at one
  · contradiction
  split at one
  · contradiction
  split at one
  · contradiction
  split at two
  · contradiction
  exact Option.some.inj (one.symm.trans two)

/-- The decoded execution under a given environment has exactly one trace
    ending at the caller continuation, where none of the linked images fetch. -/
theorem first_return_unique {R : Type} {programs : R → Program} {target : Word} {s t u : State}
    {scope : BorrowScope} {environment : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    {eventsA eventsB : List InstructionObservation}
    (runA : LinkedSchedule programs environment tick s eventsA t)
    (runB : LinkedSchedule programs environment tick s eventsB u)
    (completeA : t.pc = target) (completeB : u.pc = target)
    (outside : ∀ r, (programs r).fetch target = none) :
    eventsA = eventsB ∧ t = u := by
  induction runA generalizing u eventsB with
  | nil tick start =>
    cases runB with
    | nil => exact ⟨rfl, rfl⟩
    | @step _ _ _ _ routine _ _ _ site _ _ _ _ =>
      have samePC : (environment.advance tick start).pc = start.pc := by
        simpa only [projection_pc] using congrArg State.pc (environment.cpu tick start)
      rw [samePC, completeA, outside routine] at site
      contradiction
  | @step i start final op routine tail _ _ site aFetched _ _ _ ih =>
    cases runB with
    | nil =>
      have samePC : (environment.advance i start).pc = start.pc := by
        simpa only [projection_pc] using congrArg State.pc (environment.cpu i start)
      rw [samePC, completeB, outside routine] at site
      contradiction
    | @step _ _ other next _ last _ _ _ bFetched _ _ bRest =>
      have equal := fetched_operation_unique aFetched bFetched
      subst next
      obtain ⟨events, states⟩ := ih bRest completeA completeB
      exact ⟨congrArg (List.cons _) events, states⟩

/-- No modeled execution can continue within the borrowed images after the
    caller continuation. Every possibly interrupted run is a trace prefix. -/
theorem scheduled_trace_prefix {R : Type} {programs : R → Program} {target : Word} {s t u : State}
    {scope : BorrowScope} {environment : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    {prefixTrace fullTrace : List InstructionObservation}
    (complete : LinkedSchedule programs environment tick s fullTrace t)
    (located : t.pc = target)
    (outside : ∀ r, (programs r).fetch target = none)
    (interrupted : LinkedSchedule programs environment tick s prefixTrace u) :
    prefixTrace <+: fullTrace := by
  induction complete generalizing u prefixTrace with
  | nil tick start =>
    cases interrupted with
    | nil => exact ⟨[], rfl⟩
    | @step _ _ _ _ routine _ _ _ site _ _ _ _ =>
      have samePC : (environment.advance tick start).pc = start.pc := by
        simpa only [projection_pc] using congrArg State.pc (environment.cpu tick start)
      rw [samePC, located, outside routine] at site
      contradiction
  | @step i start final op routine tail _ _ site aFetched _ _ _ ih =>
    cases interrupted with
    | nil => exact List.nil_prefix
    | @step _ _ other next _ last _ _ _ bFetched _ _ bRest =>
      have equal := fetched_operation_unique aFetched bFetched
      subst next
      obtain ⟨rest, tailEq⟩ := ih located bRest
      exact ⟨rest, congrArg (List.cons _) tailEq⟩

theorem Entry.firstReturn {s : State} (h : Entry s) (curve : CurveConstants s)
    (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ events out, LinkedSchedule (images s.pc) env tick s events out ∧
      events.length ≤ instructionBound ∧ ScheduledResult s out ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scope s) (observedAccessEvent e)) ∧
      ScalarSchedule (base := s.pc) env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ ∧
      (∀ otherEvents otherOut, LinkedSchedule (images s.pc) env tick s otherEvents otherOut →
        otherEvents <+: events ∧
        (otherOut.pc = s.readReg64 .lr → otherEvents = events ∧ otherOut = out)) := by
  obtain ⟨events, out, run, bound, result, first, access, platform⟩ :=
    h.scheduledReturn curve env tick fpcr
  refine ⟨events, out, run, bound, result, first, access, platform, ?_⟩
  intro otherEvents otherOut other
  exact ⟨scheduled_trace_prefix run result.continuation h.continuationUnfetched other,
    fun otherPC => first_return_unique other run otherPC result.continuation h.continuationUnfetched⟩

end Discv5.Imported.Secp256k1Verify.ARM64
