import Requirements.Discv5ShellReceiveX86_64Windows

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.X86_64.Linux (erase)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem reference_proof : requirements.reference := by
  intro g api table socket deadline owner out trace effects plan entry inputs run
  obtain ⟨receipts, exchange, reference, ret, image, _, _, due⟩ :=
    plan.correct entry (plan.valid_of_return entry inputs run) inputs run
  exact ⟨receipts, exchange, reference, ret.status, image, due⟩

theorem abi_proof : requirements.abi := by
  intro g api table socket deadline owner out trace effects plan entry inputs run
  obtain ⟨effects₀, expected, accepted⟩ := plan.refines entry (plan.valid_of_return entry inputs run)
  obtain ⟨_, replay, returned⟩ := run
  exact expected.abi entry replay returned (inputs.trans accepted.symm)

theorem memory_proof : requirements.memorySafety := by
  intro g api table socket deadline owner out trace effects plan entry inputs run
  obtain ⟨receipts, exchange, _, ret, _, _, _, _⟩ := plan.correct entry (plan.valid_of_return entry inputs run) inputs run
  obtain ⟨_, replay, returned⟩ := run
  exact ⟨replay.traceWithin entry, ret.frame, exchange.receiveInto entry replay returned, rfl, rfl⟩

theorem termination_proof : requirements.termination := by
  constructor
  · intro g api table socket deadline owner plan entry valid
    obtain ⟨effects, proof, accepted⟩ := plan.refines entry valid
    obtain ⟨out, trace, receipts, replay, exchange, reference, count, ret, image⟩ := proof
    have refined : Refines g api owner socket deadline (plan.event deadline) effects :=
      ⟨out, trace, receipts, replay, exchange, reference, count, ret, image⟩
    refine ⟨out, trace, effects, ⟨none, replay, ret.pc⟩, accepted, count, ?_, ?_⟩
    · intro other more actual inputs run
      obtain ⟨_, ran, returned⟩ := run
      obtain ⟨states, observations, effectsEq, _⟩ :=
        replay.finished_unique entry ret.pc ran returned (inputs.trans accepted.symm)
      exact ⟨states, observations, effectsEq⟩
    · intro mid observed used pending remaining run inputPrefix
      obtain ⟨bounded, calls⟩ := refined.prefix_bound entry run (accepted.trans inputPrefix)
      exact ⟨bounded, calls, run.traceWithin entry⟩
  · intro g api table socket deadline owner first entry
    exact pending_poll_safe entry first

theorem concurrency_proof : requirements.concurrency := by
  constructor
  · intro g api table socket deadline owner s out old pending trace effects address byte
      entry peer _ _ run
    exact ⟨entry.peer peer byte, run.commute entry peer byte⟩
  · constructor
    · intro g api table socket deadline owner s out old pending trace effects address byte n
        entry peer _ _ run fits
      exact run.commutePrefixes entry peer byte n fits
    · intro g api table socket deadline owner fd identity entry apart
      exact entry.other_descriptor fd identity apart

private theorem public_pair {g api table socket deadline owner alternate out other trace more effects actual}
    (entry : Entry g api table socket deadline owner)
    (entry₂ : Entry g api table socket deadline alternate)
    (plan : Schedule socket)
    (inputs : plan.Accepts deadline effects)
    (pair : PairPublic (g := g) (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual)) :
    trace = more ∧ erase (hidden owner) out = erase (hidden owner) other := by
  obtain ⟨receipts, exchange, _, _, _, _, _, _⟩ := plan.correct entry (plan.valid_of_return entry inputs pair.2.2.1) inputs pair.2.2.1
  obtain ⟨same, publicEffects, ⟨final, left, leftPC⟩, ⟨final₂, right, rightPC⟩⟩ := pair
  exact left.public entry entry₂ same right same publicEffects
    (exchange.receiveInto entry left leftPC) leftPC rightPC

theorem publicTrace_proof : requirements.publicTrace := by
  intro g api table socket deadline owner alternate out other trace more effects actual plan entry entry₂ inputs pair
  exact (public_pair entry entry₂ plan inputs pair).1

theorem disclosure_proof : requirements.disclosure := by
  intro g api table socket deadline owner alternate out other trace more effects actual plan entry entry₂ inputs pair
  exact (public_pair entry entry₂ plan inputs pair).2

theorem timing_proof : requirements.timing := by
  intro cost g api table socket deadline owner alternate out other trace more effects actual plan entry entry₂ inputs pair
  rw [(public_pair entry entry₂ plan inputs pair).1]

theorem effects_proof : requirements.effects := by
  intro g api table socket deadline owner out trace effects entry run
  obtain ⟨plan, inputs⟩ := Replay.scheduleTotal entry run
  have valid := plan.valid_of_return entry inputs run
  obtain ⟨receipts, exchange, execution, _, _, owns, bound, _⟩ := plan.correct entry valid inputs run
  exact ⟨owns, bound, plan, receipts, inputs, exchange, execution⟩

theorem equal : Equal requirements where
  reference := reference_proof
  abi := abi_proof
  memorySafety := memory_proof
  termination := termination_proof
  concurrency := concurrency_proof
  publicTrace := publicTrace_proof
  disclosure := disclosure_proof
  timing := timing_proof
  effects := effects_proof

end Discv5.ShellReceive.X86_64.Windows
