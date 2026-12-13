import ImportedProofs.Secp256k1LiftX.ARM64.Platform

namespace Discv5.Imported.Secp256k1LiftX.ARM64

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
theorem first_return_unique {base target : Word} {s t u : State}
    {scope : BorrowScope} {environment : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    {eventsA eventsB : List InstructionObservation}
    (runA : LinkedSchedule (images base) environment tick s eventsA t)
    (runB : LinkedSchedule (images base) environment tick s eventsB u)
    (completeA : t.pc = target) (completeB : u.pc = target)
    (outside : ∀ r, (images base r).fetch target = none) :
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
theorem scheduled_trace_prefix {base target : Word} {s t u : State}
    {scope : BorrowScope} {environment : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    {prefixTrace fullTrace : List InstructionObservation}
    (complete : LinkedSchedule (images base) environment tick s fullTrace t)
    (located : t.pc = target)
    (outside : ∀ r, (images base r).fetch target = none)
    (interrupted : LinkedSchedule (images base) environment tick s prefixTrace u) :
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

theorem first_return_contract {s : State} (entry : LiftEntry s)
    (continuation : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none)
    (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat) :
    ∃ events out, LinkedSchedule (images s.pc) environment tick s events out ∧
      events.length ≤ 120000 ∧
      (∀ e ∈ events, CallAccess (wrapperScope s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      (∀ addr, (wrapperScope s).protected addr → ¬(wrapperScope s).exclusive addr →
        out.mem.cells addr = s.mem.cells addr) ∧
      (∀ otherEvents otherOut, LinkedSchedule (images s.pc) environment tick s otherEvents otherOut →
        otherEvents <+: events ∧
        (otherOut.pc = s.readReg64 .lr → otherEvents = events ∧ otherOut = out)) ∧
      match liftX (originalTag s).toNat (originalX s) with
      | none => out.readReg64 .x0 = 5#64 ∧ rejectionMemory s out
      | some point => out.readReg64 .x0 = 0#64 ∧ returnedPoint s out = montgomeryPoint point := by
  obtain ⟨events, out, run, cost, access, first, pc, live, abi, frame, value⟩ :=
    first_return_abi entry continuation environment tick
  refine ⟨events, out, run, cost, access, first, pc, live, abi, frame, ?_, value⟩
  intro otherEvents otherOut other
  exact ⟨scheduled_trace_prefix run pc continuation other,
    fun otherPC => first_return_unique other run otherPC pc continuation⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
