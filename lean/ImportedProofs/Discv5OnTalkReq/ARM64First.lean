import ImportedProofs.Discv5OnTalkReq.ARM64Map

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

namespace Start
variable (o : Start l i id code initial)
include o

omit o in
theorem called_frame : CallFrame l code (pushed initial 6).mem (first initial).mem :=
  fun _ _ _ => rfl

theorem args : Args l id (first initial) := by
  have parsed : Parsed (first initial).mem l id :=
    parsed_kept o.space o.save called_frame o.parsed
  exact ⟨o.arch,o.sp,o.work,parsed⟩

theorem enter (m : ReqidOut.ARM64.TalkMapping (first initial) code) :
    ReqidOut.ARM64.Entry (first initial) := by
  exact finish_entry o.args o.space m o.entry.running

end Start
end Discv5.OnTalkReq.ARM64
