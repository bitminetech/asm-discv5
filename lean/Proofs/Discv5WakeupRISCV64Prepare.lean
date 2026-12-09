import Proofs.Discv5WakeupRISCV64Stack

namespace Discv5.Wakeup.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Preserve the scratch argument after the stack frame has been saved. -/
theorem prepare_scratch {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s) :
    let saved := prologueState p base s values
    let ready := writeAdvance base 5 saved .s10 (scratch s) (sitePC base 6)
    Replay base (link s) s (prologueTrace base s ++ [event base 5]) ready ∧
      Cursor p s base 6 ready ∧ Gpr.read ready .s10 = some (scratch s) := by
  obtain ⟨first, cursor⟩ := prologue entry values
  have arg : Gpr.read (prologueState p base s values) .a0 = some (scratch s) :=
    (prologue_read_other values .a0 (by decide)).trans entry.scratchReg
  obtain ⟨step, next⟩ := cursor.moveAt (j:=6) entry .s10 .a0 (scratch s)
    ((Gpr.read_prepared _ _ _ _).trans arg) rfl rfl
  exact ⟨first.append step, next, Gpr.read_result _ _ _ _ _ _ (by decide)⟩

end Discv5.Wakeup.RISCV64
