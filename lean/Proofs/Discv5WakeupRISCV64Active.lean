import Proofs.Discv5WakeupRISCV64Marker

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- An active request reads its deadline and updates the minimum without a data-dependent branch. -/
theorem active_slot {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 21 s)
    (pointer current : Address) (havePointer : Gpr.read s .t1 = some pointer)
    (haveCurrent : Gpr.read s .s0 = some current)
    (span : Span (timerState p initial) (pointer + 128#64) 8)
    (aligned : (pointer + 128#64).toNat % 8 = 0) :
    let deadline := readWord p s (pointer + 128#64)
    ∃ t, Replay base (link initial) s ([event base 21 (pointer + 128#64)] ++ Selection.events .request base) t ∧
      Cursor p initial base 27 t ∧ Gpr.read t .s0 = some (if deadline < current then deadline else current) ∧
      t.mem = s.mem ∧ ∀ reg : Gpr, reg ≠ .s0 → reg ≠ .a3 → reg ≠ .a4 → reg.read t = reg.read s := by
  let deadline := readWord p s (pointer + 128#64)
  have address : datum s (.Regidx (.t1 : Gpr).number) = pointer := by
    simp [datum, Gpr.number, Gpr.read] at havePointer ⊢
    rw [havePointer]
    rfl
  obtain ⟨read, at22⟩ := cursor.wordAt (j:=22) entry .a4 .t1 pointer 128
    ((Gpr.read_prepared _ _ _ _).trans havePointer) rfl rfl address (.inr (.inr span)) aligned
  let a := writeAdvance base 21 s .a4 deadline (sitePC base 22)
  have candidate : Gpr.read a .a4 = some deadline := Gpr.read_result _ _ _ _ _ _ (by decide)
  have existing : Gpr.read a .s0 = some current :=
    (Gpr.read_other _ _ _ _ _ _ _ (by decide)).trans haveCurrent
  obtain ⟨t, selection, finish, result, memory, kept⟩ := Selection.run .request entry at22 current deadline existing candidate
  refine ⟨t, read.append selection, finish, result, ?_, ?_⟩
  · rw [memory, advance_mem]
  · intro reg old tmp candidate
    rw [kept reg old tmp candidate]
    exact Gpr.read_other _ _ _ _ _ _ _ candidate

end Discv5.Wakeup.RISCV64
