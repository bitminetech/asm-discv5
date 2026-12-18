import ImportedProofs.Discv5OnMessagePacket.ARM64Permission

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout}
variable {initial s : State}

open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem prologue_allowed (entry : SaveEntry initial) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (beginTrace initial) := by
  refine .cons (authorize entry 0 (BitVec.add_zero _).symm trivial (frame_zero valid)) ?_
  refine .cons (authorize entry 1 rfl trivial trivial) ?_
  refine .cons (authorize entry 2 rfl trivial (frame_access valid 16 16 (by change _ ≤ 96; decide))) ?_
  refine .cons (authorize entry 3 rfl trivial (frame_access valid 32 16 (by change _ ≤ 96; decide))) ?_
  refine .cons (authorize entry 4 rfl trivial (frame_access valid 48 16 (by change _ ≤ 96; decide))) ?_
  refine .cons (authorize entry 5 rfl trivial (frame_access valid 64 16 (by change _ ≤ 96; decide))) ?_
  refine .cons (authorize entry 6 rfl trivial (frame_access valid 80 16 (by change _ ≤ 96; decide))) ?_
  exact .nil

theorem restore_allowed (entry : SaveEntry initial) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (finishTrace initial) := by
  refine .cons (authorize entry 48 rfl (frame_access valid 80 16 (by change _ ≤ 96; decide)) trivial) ?_
  refine .cons (authorize entry 49 rfl (frame_access valid 64 16 (by change _ ≤ 96; decide)) trivial) ?_
  refine .cons (authorize entry 50 rfl (frame_access valid 48 16 (by change _ ≤ 96; decide)) trivial) ?_
  refine .cons (authorize entry 51 rfl (frame_access valid 32 16 (by change _ ≤ 96; decide)) trivial) ?_
  refine .cons (authorize entry 52 rfl (frame_access valid 16 16 (by change _ ≤ 96; decide)) trivial) ?_
  refine .cons (authorize entry 53 rfl (frame_zero valid) trivial) ?_
  refine .cons (authorize entry 54 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnMessagePacket.ARM64
