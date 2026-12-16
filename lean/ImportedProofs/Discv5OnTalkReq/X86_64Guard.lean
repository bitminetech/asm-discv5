import ImportedProofs.Discv5OnTalkReq.X86_64Access

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Every)

theorem checked (o : Start l i id code initial) :
    Every (Authorized l id (callerCode initial).Contains)
      ((startTrace initial) ++ (middle initial.rip (stack initial).base l id) ++ (finishTrace initial)) := by
  rw [startTrace,(setup_cursor initial).2.1]
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) trivial (byte_access l id)) ?_
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.OnTalkReq.X86_64
