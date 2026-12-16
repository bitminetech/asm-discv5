import ImportedProofs.Discv5OnTalkReq.RISCV64Spill
import ImportedProofs.Discv5OnTalkReq.RISCV64Map

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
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

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

namespace Start
variable (o : Start p base l i id code initial)
include o

omit o in
theorem called_frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (first p base initial l)) :=
  fun _ _ _ => rfl

theorem args : Args p l id (first p base initial l) := by
  have parsed : Parsed (ramView p (first p base initial l)) l id :=
    parsed_kept o.space o.save called_frame o.parsed
  obtain ⟨top,work⟩ := o.initial_regs
  refine ⟨o.arch,?_,?_,parsed⟩
  · unfold stackPointer
    rw [top]; rfl
  · rw [ReqidOut.RISCV64.scratch,work]; rfl

theorem enter (m : ReqidOut.RISCV64.TalkMapping p (first p base initial l) (childPC base .identifier) code) :
    ReqidOut.RISCV64.Entry p (first p base initial l) (childPC base .identifier) := by
  obtain ⟨top,work⟩ := o.initial_regs
  refine finish_entry o.args o.space m ?_ ?_ ?_ ?_ o.saved_present
  · exact read_put _ _ _
  · change _ = some (stackPointer _)
    rw [o.args.sp]; exact top
  · rw [o.args.work]; exact work
  · unfold link
    rw [first_link]; rfl

end Start
end Discv5.OnTalkReq.RISCV64
