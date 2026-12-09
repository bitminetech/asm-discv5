import Proofs.Discv5WakeupRISCV64ScanEntry
import Proofs.Discv5ActionRISCV64Data

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Action.RISCV64 (region_span aligned_offset)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000

theorem scan_readable {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (i n : Nat) (fits : i + n ≤ 32) :
    scanReadable p s (statePointer p s + BitVec.ofNat 64 (233136 + 152 * i)) n := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    let region := timerState p s
    have valid : region.Valid := entry.stateValid
    have stateAlign : region.base.toNat % 8 = 0 := entry.stateAligned
    have size : region.size = 233136 + 32 * 152 := rfl
    have bound : region.base.toNat + (233136 + 152 * i + 128) < 2^64 := by
      change region.base.toNat + region.size ≤ 2^64 at valid
      rw [size] at valid
      omega
    have offsets : (statePointer p s + BitVec.ofNat 64 (233136 + 152 * i)) + 124#64 =
        region.base + BitVec.ofNat 64 (233136 + 152 * i + 124) := by
      change (region.base + _) + _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have offsetd : (statePointer p s + BitVec.ofNat 64 (233136 + 152 * i)) + 128#64 =
        region.base + BitVec.ofNat 64 (233136 + 152 * i + 128) := by
      change (region.base + _) + _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have mark : Span region (region.base + BitVec.ofNat 64 (233136 + 152 * i + 124)) 1 :=
      region_span valid (by rw [size]; omega)
    have dead : Span region (region.base + BitVec.ofNat 64 (233136 + 152 * i + 128)) 8 :=
      region_span valid (by rw [size]; omega)
    have align : (region.base + BitVec.ofNat 64 (233136 + 152 * i + 128)).toNat % 8 = 0 :=
      aligned_offset bound stateAlign (by omega)
    have next : (statePointer p s + BitVec.ofNat 64 (233136 + 152 * i)) + 152#64 =
        statePointer p s + BitVec.ofNat 64 (233136 + 152 * (i+1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
    change (timerState p s).Contains _ ∧ Span (timerState p s) _ 8 ∧ _ ∧ _
    rw [offsets, offsetd, next]
    exact ⟨by simpa using mark 0 (by decide), dead, align, ih (i+1) (by omega)⟩

theorem all_requests_readable {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) :
    scanReadable p s (statePointer p s + 233136#64) 32 := by
  simpa using scan_readable entry 0 32 (by decide)

end Discv5.Wakeup.RISCV64
