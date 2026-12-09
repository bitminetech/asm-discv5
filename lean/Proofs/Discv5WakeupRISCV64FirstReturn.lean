import Proofs.Discv5WakeupRISCV64Concurrency

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

def FirstReturn (s : Machine) (trace : Transcript) : Prop :=
  (∀ e ∈ trace.before, e.pc ≠ link s) ∧ (∀ e ∈ trace.after, e.pc ≠ link s) ∧
  (∀ e ∈ trace.action.body, e.pc ≠ link s) ∧ (∀ e ∈ trace.action.child, e.pc ≠ link s)

theorem Replay.before_stop {base stop : Address} {s t : Machine} {trace : List Access}
    (run : Replay base stop s trace t) : ∀ e ∈ trace, e.pc ≠ stop := by
  induction run with
  | done => simp
  | next site member pc inside fetched decoded retired rest ih =>
    intro e seen
    simp only [List.mem_cons] at seen
    rcases seen with rfl | tail
    · exact inside
    · exact ih e tail

theorem first_return {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) : FirstReturn s trace := by
  have safe := memory_safety entry data completed
  cases completed with
  | returned leading pc action trailing ret =>
    refine ⟨leading.before_stop, trailing.before_stop, ?_, ?_⟩
    · intro e seen equal
      obtain ⟨_, _, _, _, _, _, actionBody, _⟩ := safe.2.2.1
      exact data.linkOutsideAction (.inl (equal ▸ (actionBody e seen).1))
    · intro e seen equal
      obtain ⟨_, _, _, _, _, _, _, actionChild⟩ := safe.2.2.1
      exact data.linkOutsideAction (.inr (equal ▸ (actionChild e seen).1))

end Discv5.Wakeup.RISCV64
