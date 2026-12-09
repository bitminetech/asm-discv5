import Proofs.Discv5WakeupRISCV64Saved
import Proofs.Discv5WakeupRISCV64ActionResult

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- The action contract preserves each caller save word when its private stack
and published result are disjoint from that word's physical backing. -/
theorem action_preserves_saved {p : Placement} {initial before after : Machine}
    (values : SavedValues initial)
    (saved : ∀ save : Saved, readWord p before (save.address initial) = save.value values)
    (result : Discv5.Action.RISCV64.Result p before after)
    (awayStack : ∀ save : Saved, ∀ i < 8, ¬ Discv5.Action.RISCV64.OwnStack p before
      (p.physical (save.address initial + BitVec.ofNat 64 i)))
    (awayOutput : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
      (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
      (Discv5.Action.RISCV64.argKind before) ≠ none → ∀ save : Saved, ∀ i < 8,
      ¬ Discv5.Action.RISCV64.Published p before (p.physical (save.address initial + BitVec.ofNat 64 i))) :
    ∀ save : Saved, readWord p after (save.address initial) = save.value values := by
  intro save
  have unchanged (i : Nat) (fit : i < 8) :
      after.mem[(p.physical (save.address initial + BitVec.ofNat 64 i)).toNat]? =
        before.mem[(p.physical (save.address initial + BitVec.ofNat 64 i)).toNat]? := by
    unfold Discv5.Action.RISCV64.Result at result
    cases h : Discv5.Action.reference (Discv5.Action.RISCV64.capacity p before)
        (Discv5.Action.RISCV64.used p before) (Discv5.Action.RISCV64.size before)
        (Discv5.Action.RISCV64.argKind before) with
    | none =>
      rw [h] at result
      exact result.2 _ (awayStack save i fit)
    | some reservation =>
      rw [h] at result
      exact result.2.2.2 _ (awayStack save i fit) (awayOutput (by rw [h]; simp) save i fit)
  have same : readWord p after (save.address initial) = readWord p before (save.address initial) := by
    unfold readWord Discv5.Action.RISCV64.readWord
    apply mappedBytes_equal
    intro i hi
    change (after.mem[(p.physical (save.address initial + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [unchanged i hi]
    rfl
  exact same.trans (saved save)

end Discv5.Wakeup.RISCV64
