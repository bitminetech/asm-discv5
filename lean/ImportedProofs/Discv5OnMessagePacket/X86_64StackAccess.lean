import ImportedProofs.Discv5OnMessagePacket.X86_64Permission

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout}
variable {initial s : Cpu}

open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem prologue_allowed (entry : SaveEntry initial) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (beginTrace initial) := by
  refine .cons (authorize entry 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access valid 8 (by decide))) ?_
  refine .cons (authorize entry 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access valid 16 (by decide))) ?_
  refine .cons (authorize entry 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access valid 24 (by decide))) ?_
  refine .cons (authorize entry 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access valid 32 (by decide))) ?_
  refine .cons (authorize entry 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access valid 40 (by decide))) ?_
  refine .cons (authorize entry 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access valid 48 (by decide))) ?_
  refine .cons (authorize entry 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem restore_allowed (entry : SaveEntry initial) (valid : (localStack initial).Valid) :
    Every (Allowed l initial) (finishTrace initial) := by
  refine .cons (authorize entry 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 50 rfl (by exact of_decide_eq_true rfl) (spill_access valid 48 (by decide)) trivial) ?_
  refine .cons (authorize entry 51 rfl (by exact of_decide_eq_true rfl) (spill_access valid 40 (by decide)) trivial) ?_
  refine .cons (authorize entry 52 rfl (by exact of_decide_eq_true rfl) (spill_access valid 32 (by decide)) trivial) ?_
  refine .cons (authorize entry 53 rfl (by exact of_decide_eq_true rfl) (spill_access valid 24 (by decide)) trivial) ?_
  refine .cons (authorize entry 54 rfl (by exact of_decide_eq_true rfl) (spill_access valid 16 (by decide)) trivial) ?_
  refine .cons (authorize entry 55 rfl (by exact of_decide_eq_true rfl) (spill_access valid 8 (by decide)) trivial) ?_
  refine .cons (authorize entry 56 rfl (by exact of_decide_eq_true rfl) (link_access valid) trivial) ?_
  exact .nil

end Discv5.OnMessagePacket.X86_64
