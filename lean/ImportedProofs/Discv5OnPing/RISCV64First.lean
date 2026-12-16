import ImportedProofs.Discv5OnPing.RISCV64Spill
import ImportedProofs.Discv5OnPing.RISCV64Item

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

namespace Start
variable (o : Start p base l i r code initial)
include o

omit o in
theorem called_frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (first p base initial l)) :=
  fun _ _ _ => rfl

variable {d : Table} (data : Table.Incoming (ramView p initial) l d)

theorem scratch : SameBytes (ramView p initial) (ramView p (first p base initial l)) l.scratch :=
  scratch_kept o.space o.save called_frame

include data

theorem incoming : Table.Incoming (ramView p (first p base initial l)) l d :=
  data.keep o.space.inner.valid o.scratch

theorem field_args : FieldArgs p l d (first p base initial l) := by
  obtain ⟨top,work⟩ := o.initial_regs
  have index : (first p base initial l).regs.get? .x11 = some 1#64 := by
    unfold first fieldCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    rfl
  have atPC : (first p base initial l).regs.get? .PC = some (childPC base .field) := read_put _ _ _
  refine ⟨⟨o.arch,?_,?_⟩,?_,?_,(o.incoming data).toDecoded,?_,?_,?_,?_⟩
  · unfold stackPointer; rw [top]; rfl
  · unfold stackPointer; rw [top]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.pc,atPC]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.scratch,work]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.argument,index]; rfl
  · rw [Discv5.Model.MsgField.RISCV64.link,first_link]; rfl

theorem field_entry (m : FieldMapping p (first p base initial l) d code) :
    Discv5.Requirements.MsgField.RISCV64.Entry (view p (first p base initial l)) (first p base initial l) d.shape :=
  (o.field_args data).enter o.space m

end Start
end Discv5.OnPing.RISCV64
