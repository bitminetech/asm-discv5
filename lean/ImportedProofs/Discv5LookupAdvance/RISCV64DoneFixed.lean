import ImportedProofs.Discv5LookupAdvance.RISCV64RequestPost
noncomputable section
namespace Discv5.EmitDone.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (fixedRegs)

theorem lookup_fixed {p : Placement} {actual : Nat} {s t : Machine} {base : Address}
    {events : Transcript} (entry : Entry p actual s base) (path : Completed base s t events) :
    fixedRegs t = fixedRegs s := by
  have kept := RISCV64.discv5_emit_done.equal.effects p actual s base t events entry path
  exact Prod.ext (kept.registers .x3 rfl) (kept.registers .x4 rfl)

end Discv5.EmitDone.RISCV64
