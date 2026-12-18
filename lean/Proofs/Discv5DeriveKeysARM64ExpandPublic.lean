import Proofs.Discv5DeriveKeysARM64FinishTrace

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)

variable {s t u v : State} {layout : LinkLayout} {l : Resources layout s} {k : Resources layout t}

set_option maxHeartbeats 1000000

/-- Compare the two actual streams up to the caller's continuation. Fetch
uses memory, so the expansion return address, which still has executable
instructions, cannot itself be treated as a fetch boundary. -/
theorem Success.expand_unique (one : Success l u) (w : Wrapper layout s)
    {y : State} {ys : List InstructionObservation}
    (other : PairedRun ((one.expandReady.dispatch l.geometry layout).invocation
      l.geometry l.grants l.hash) y ys) : one.expandEvents = ys := by
  have site := one.expandReady.dispatch l.geometry layout
  have pc : one.final.pc = s.pc + 312#64 := one.expandRun.result.pc.trans site.link
  obtain ⟨a, haltA⟩ := w.success l.toAdmitted one.active pc one.published one.leaving
  obtain ⟨active, atLink⟩ := site.resume l.geometry other.result other.run
  obtain ⟨published, ready, _⟩ := active.complete l.toAdmitted atLink
    one.expandReady.answer (site.derived other.result).2
  obtain ⟨b, haltB⟩ := w.success l.toAdmitted active atLink published ready
  have eq := ((hash_trace one.expandRun.run).append a).until_blocked
    ((hash_trace other.run).append b) haltA haltB
  have len := congrArg List.length eq.1
  rw [List.length_append, List.length_append, ending_length, ending_length] at len
  have same : one.expandEvents.length = ys.length := Nat.add_right_cancel len
  have cut := congrArg (List.take one.expandEvents.length) eq.1
  rw [List.take_left, same, List.take_left] at cut
  exact cut

theorem Success.expand_public (one : Success l u) (two : Success k v) (p : Public s t)
    (first : Wrapper layout s) (second : Wrapper layout t) :
    one.expandEvents = two.expandEvents := by
  obtain ⟨_, _, _, left, right⟩ := one.expand_pair two p
  exact (one.expand_unique first left).trans (two.expand_unique second right).symm

end Discv5.DeriveKeys.ARM64
