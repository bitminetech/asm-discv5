import ImportedProofs.Discv5OnPing.ARM64Back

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

open Discv5.PacketEncode.ARM64 (fixedRegs)
variable {d : Table}

theorem memory_frame (eq : t.mem = s.mem) : CallFrame l code s.mem t.mem := by
  intro q _ _
  rw [eq]

namespace Start
variable (o : Start l i r code initial)
include o

omit o in
theorem uint_frame (eq : t.mem = (first initial).mem) :
    CallFrame l code (pushed initial 6).mem (uintCall initial.pc t).mem := by
  have same : CallFrame l code (pushed initial 6).mem t.mem :=
    CallFrame.trans called_frame (memory_frame eq)
  exact same

theorem uint_args (data : Table.Incoming initial.mem l d)
    (h : Back l initial 10 t) (eq : t.mem = (first initial).mem) (arg : t.readReg64 .x0 = d.field l) :
    ItemArgs l d (uintCall initial.pc t) := by
  have incoming := data.keep o.space.inner.valid (scratch_kept o.space o.save (uint_frame eq))
  exact ⟨⟨o.arch,h.sp,h.live⟩,h.work,arg,incoming⟩

end Start
end Discv5.OnPing.ARM64
