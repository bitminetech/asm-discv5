import ImportedProofs.Discv5Reply.ARM64Start

namespace Discv5.Reply.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


namespace Start
variable (o : Start l i r code initial)
include o

theorem args : Args l r (first initial) := by
  refine ⟨o.arch,o.sp,o.work,o.kind,?_⟩
  change initial.readReg64 .x2 - (initial.readReg64 .x0 + 11016#64) = _
  rw [o.last,o.work]
  rw [BitVec.add_comm (payload l).base]
  exact BitVec.add_sub_cancel _ (payload l).base

omit o in
theorem called_frame : CallFrame l code (pushed initial 6).mem (first initial).mem :=
  fun _ _ _ => rfl

theorem enter (m : MsgFinish.ARM64.ReplyMapping (first initial) code) :
    MsgFinish.ARM64.Entry (first initial) := by
  exact finish_entry o.args o.space m o.entry.running

end Start
end Discv5.Reply.ARM64
