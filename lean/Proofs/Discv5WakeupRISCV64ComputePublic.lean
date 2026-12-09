import Proofs.Discv5WakeupRISCV64Public
import Proofs.Discv5WakeupRISCV64Reference

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

theorem scan_trace_prepared {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) (pointer : Address) (n : Nat)
    (readable : scanReadable p s pointer n) :
    scanTrace p (preparedState p base s values) base pointer n = scanTrace p s base pointer n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    have mark := prepared_timer_byte entry values (.inr readable.1)
    simp only [scanTrace, slotTrace, markerAt, mark, ih _ readable.2.2.2]
    rfl

theorem compute_trace_prepared {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) :
    computeTrace p (preparedState p base s values) base (scratch s) (statePointer p s) =
      computeTrace p s base (scratch s) (statePointer p s) := by
  have refresh := prepared_timer_word entry values (timer_word_span entry 168 (by decide))
  have scan := scan_trace_prepared entry values (statePointer p s + 233136#64) 32 (all_requests_readable entry)
  simp only [computeTrace, refreshAt, refresh, scan]

/-- For matching public refresh presence and request activity, the complete
compute trace is independent of both deadline values and ordering. -/
theorem compute_trace_public (p q : Placement) (s t : Machine) (base scratchAddr state : Address)
    (refresh : refreshAt p s state = 0#64 ↔ refreshAt q t state = 0#64)
    (activity : ∀ i < 32,
      (markerAt p s (state + 233136#64 + BitVec.ofNat 64 (152 * i)) = 0#8 ↔
       markerAt q t (state + 233136#64 + BitVec.ofNat 64 (152 * i)) = 0#8)) :
    computeTrace p s base scratchAddr state = computeTrace q t base scratchAddr state := by
  have scan := scan_trace_public p q s t base (state + 233136#64) 32 activity
  have refreshTraceEq : refreshTrace base (refreshAt p s state) = refreshTrace base (refreshAt q t state) := by
    by_cases zero : refreshAt p s state = 0#64
    · have other := refresh.mp zero
      simp [refreshTrace, zero, other]
    · have other : refreshAt q t state ≠ 0#64 := fun h => zero (refresh.mpr h)
      simp [refreshTrace, zero, other]
  simp only [computeTrace, refreshTraceEq, scan]

end Discv5.Wakeup.RISCV64
