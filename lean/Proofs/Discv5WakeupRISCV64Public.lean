import Proofs.Discv5WakeupRISCV64Scan

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- The scan reveals request activity and addresses, but not deadline order. -/
theorem scan_trace_public (p q : Placement) (s t : Machine) (base pointer : Address) (n : Nat)
    (sameActivity : ∀ i < n,
      (markerAt p s (pointer + BitVec.ofNat 64 (152 * i)) = 0#8 ↔
       markerAt q t (pointer + BitVec.ofNat 64 (152 * i)) = 0#8)) :
    scanTrace p s base pointer n = scanTrace q t base pointer n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    have first : markerAt p s pointer = 0#8 ↔ markerAt q t pointer = 0#8 := by
      simpa using sameActivity 0 (by omega)
    have rest : ∀ i < n,
        (markerAt p s ((pointer + 152#64) + BitVec.ofNat 64 (152 * i)) = 0#8 ↔
         markerAt q t ((pointer + 152#64) + BitVec.ofNat 64 (152 * i)) = 0#8) := by
      intro i hi
      have next := sameActivity (i + 1) (by omega)
      have address : (pointer + 152#64) + BitVec.ofNat 64 (152 * i) =
          pointer + BitVec.ofNat 64 (152 * (i + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1
        apply congrArg (BitVec.ofNat 64)
        omega
      simpa [address] using next
    have tail := ih (pointer + 152#64) rest
    simp only [scanTrace, slotTrace, tail]
    by_cases empty : markerAt p s pointer = 0#8
    · have eq := first.mp empty
      simp [empty, eq]
    · have eq : markerAt q t pointer ≠ 0#8 := fun h => empty (first.mpr h)
      simp [empty, eq]

end Discv5.Wakeup.RISCV64
