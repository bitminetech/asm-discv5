import ImportedProofs.Discv5OnPing.ARM64Item

namespace Discv5.OnPing.ARM64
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

omit o in
theorem called_frame : CallFrame l code (pushed initial 6).mem (first initial).mem :=
  fun _ _ _ => rfl

variable {d : Table} (data : Table.Incoming initial.mem l d)

theorem scratch : SameBytes initial.mem (first initial).mem l.scratch :=
  scratch_kept o.space o.save called_frame

include data

theorem incoming : Table.Incoming (first initial).mem l d :=
  data.keep o.space.inner.valid o.scratch

theorem field_args : FieldArgs l d (first initial) := by
  exact ⟨⟨o.arch,o.sp,o.entry.running⟩,o.work,rfl,(o.incoming data).toDecoded⟩

theorem field_entry (m : FieldMapping (first initial) d code) :
    Discv5.Requirements.MsgField.ARM64.Entry (first initial) d.shape :=
  (o.field_args data).enter o.space m

end Start
end Discv5.OnPing.ARM64
