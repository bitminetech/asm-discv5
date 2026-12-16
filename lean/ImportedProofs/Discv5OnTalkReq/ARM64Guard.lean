import ImportedProofs.Discv5OnTalkReq.ARM64Access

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

open SendMessage (Every)

theorem checked (o : Start l i id code initial) :
    Every (Authorized l id (callerCode initial).Contains)
      ((startTrace initial) ++ (middle initial.pc l id) ++ (finishTrace initial)) := by
  refine .cons (authorize o 0 (BitVec.add_zero _).symm trivial (frame_zero o)) ?_
  refine .cons (authorize o 1 rfl trivial trivial) ?_
  refine .cons (authorize o 2 rfl trivial (frame_access o 16 16 (by decide))) ?_
  refine .cons (authorize o 3 rfl trivial (frame_access o 32 16 (by decide))) ?_
  refine .cons (authorize o 4 rfl trivial (frame_access o 48 16 (by decide))) ?_
  refine .cons (authorize o 5 rfl trivial (frame_access o 64 16 (by decide))) ?_
  refine .cons (authorize o 6 rfl trivial (frame_access o 80 16 (by decide))) ?_
  refine .cons (authorize o 7 rfl trivial trivial) ?_
  refine .cons (authorize o 8 rfl trivial trivial) ?_
  refine .cons (authorize o 9 rfl trivial trivial) ?_
  refine .cons (authorize o 10 rfl trivial (byte_access l id)) ?_
  refine .cons (authorize o 11 rfl trivial trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 16 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 17 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 18 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 19 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 20 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnTalkReq.ARM64
