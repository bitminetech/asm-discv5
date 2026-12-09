import Proofs.Discv5WakeupRISCV64Compute

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem prepared_timer_byte {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) {address : Address}
    (inside : TimerByte p s address) :
    (view p (preparedState p base s values)).byteAt address = (view p s).byteAt address := by
  have memory : (preparedState p base s values).mem = (prologueState p base s values).mem := advance_mem _ _ _ _ _ _
  rw [same_view memory]
  exact prologue_timer_byte entry values inside

theorem prepared_timer_word {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) {address : Address}
    (inside : Span (timerState p s) address 8) :
    readWord p (preparedState p base s values) address = readWord p s address := by
  unfold readWord Discv5.Action.RISCV64.readWord
  apply mappedBytes_equal
  intro i hi
  exact prepared_timer_byte entry values (.inr (inside i hi))

theorem requests_prepared {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) (pointer : Address) (n : Nat)
    (readable : scanReadable p s pointer n) :
    requestsAt p (preparedState p base s values) pointer n = requestsAt p s pointer n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    have mark := prepared_timer_byte entry values (.inr readable.1)
    have word := prepared_timer_word entry values readable.2.1
    simp only [requestsAt, requestAt, markerAt, deadlineAt, mark, word, ih _ readable.2.2.2]

theorem deadline_prepared {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) :
    nextDeadline p (preparedState p base s values) (statePointer p s) = nextDeadline p s (statePointer p s) := by
  have ping := prepared_timer_word entry values (timer_word_span entry 160 (by decide))
  have refresh := prepared_timer_word entry values (timer_word_span entry 168 (by decide))
  have requests := requests_prepared entry values (statePointer p s + 233136#64) 32 (all_requests_readable entry)
  simp only [nextDeadline, pingAt, refreshAt, ping, refresh, requests]

end Discv5.Wakeup.RISCV64
