import Requirements.Discv5MessageDecryptX86_64

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (borrow_accesses_race_free)

private theorem Invocation.run (c : Invocation) (env : c.Environment) (tick : Nat) :
    ∃ out events, c.Scheduled env tick events out ∧ c.Result out ∧
      events.length ≤ openBudget c.packet.bytes c.header ∧
      (∀ e ∈ events, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.read p = c.cpu.mem.read p) := by
  obtain ⟨events, _, out, _, run, _, termination, abi, platform, status, encoded, frame, shared, permissions⟩ :=
    schedule_concurrent c.entry env tick c.cpu.mem (fun _ _ => rfl)
  have actual : c.Scheduled env tick events out :=
    Eq.mp (congrArg (fun cpu => LinkedSchedule (fullFamily c.wrapper c.copy c.gcm c.copyWord c.gcmWord)
      c.authority env tick cpu events out) (show {c.cpu with mem := c.cpu.mem} = c.cpu by cases c.cpu; rfl)) run
  exact ⟨out, events, actual, ⟨abi, platform, status, encoded, frame⟩, termination, permissions, shared⟩

private theorem public_execution (a b : Invocation) (envA : a.Environment) (envB : b.Environment)
    (tickA tickB : Nat) (same : SameCallerPublic a b) :
    ∃ eventsA eventsB outA outB, a.Scheduled envA tickA eventsA outA ∧ b.Scheduled envB tickB eventsB outB ∧
      eventsA.map observation = eventsB.map observation ∧ Returned a.cpu outA ∧ Returned b.cpu outB := by
  rcases a with ⟨baseA, copyA, gcmA, wcA, wgA, aa, cpuA, packetA, headerA, keyA, capA, entryA⟩
  rcases b with ⟨baseB, copyB, gcmB, wcB, wgB, ab, cpuB, packetB, headerB, keyB, capB, entryB⟩
  rcases same with ⟨rfl, rfl, rfl, rfl, rfl, rfl, inputs, success⟩
  exact timing_scheduled entryA entryB inputs success envA envB tickA tickB

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro c env tick
    obtain ⟨out, events, ran, result, _, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result⟩
  · intro c env tick
    obtain ⟨out, events, ran, result, _, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result.abi, result.platform⟩
  · intro c env tick
    obtain ⟨out, events, ran, result, _, accesses, frame⟩ := c.run env tick
    exact ⟨out, events, ran, result, accesses, frame⟩
  · intro c env tick
    obtain ⟨out, events, ran, result, budget, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, budget, result.abi⟩
  · intro c env tick
    obtain ⟨out, events, ran, result, _, accesses, _⟩ := c.run env tick
    exact ⟨out, events, ran, result, fun e hit step cpu =>
      borrow_accesses_race_free _ _ _ (accesses e hit) (env.permitted step cpu)⟩
  · intro a b envA envB tickA tickB same
    obtain ⟨ea, eb, oa, ob, ra, rb, trace, abiA, abiB⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨oa, ob, ea, eb, ra, rb, trace, abiA, abiB⟩
  · intro c env tick
    obtain ⟨out, events, ran, result, _, _, _⟩ := c.run env tick
    refine ⟨out, events, ran, result, fun p inside failure => result.outputFrame p inside ?_⟩
    simp [outputWrites, failure, Crypto.Baseline.Region.Contains, Crypto.HMACSHA256.regionSlice]
  · intro a b envA envB tickA tickB cost same
    obtain ⟨ea, eb, oa, ob, ra, rb, trace, _, _⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨oa, ob, ea, eb, ra, rb, congrArg (fun es : List PublicEvent => (es.map cost).sum) trace⟩
  · intro c env tick
    obtain ⟨out, events, ran, result, _, accesses, _⟩ := c.run env tick
    exact ⟨out, events, ran, result, fun e hit => (accesses e hit).2.2⟩

end Discv5.MessageDecrypt.X86_64

namespace X86_64.discv5_message_decrypt

theorem equal : Discv5.Baseline.Equal requirements := Discv5.MessageDecrypt.X86_64.equal

#print axioms equal

end X86_64.discv5_message_decrypt
