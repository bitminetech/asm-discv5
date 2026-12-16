import ImportedProofs.Discv5OnPing.ARM64Access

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

open SendMessage (Every Covers)

theorem checked_front (o : Start l i r code initial) :
    Every (Authorized l (callerCode initial).Contains)
      ((startTrace initial) ++ (uintEvents initial.pc) ++ selectTrace initial.pc) := by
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
  refine .cons (authorize o 10 rfl trivial trivial) ?_
  refine .cons (authorize o 11 rfl trivial trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  exact .nil

theorem checked_body (o : Start l i r code initial) :
    Every (Authorized l (callerCode initial).Contains)
      ((identifierEvents initial.pc) ++
       (sequenceEvents initial.pc l.scratch.base l.state) ++
       (bytesEvents initial.pc (sender l)) ++
       (portEvents initial.pc (sender l)) ++
       (replyEvents initial.pc)) := by
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 18 rfl (state_access o) trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl (sender_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl (sender_access o 0 (by decide)) trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_end (o : Start l i r code initial) :
    Every (Authorized l (callerCode initial).Contains) (finishTrace initial) := by
  refine .cons (authorize o 33 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 34 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 35 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 36 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 37 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 38 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnPing.ARM64
