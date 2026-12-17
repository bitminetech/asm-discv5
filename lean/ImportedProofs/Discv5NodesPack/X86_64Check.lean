import ImportedProofs.Discv5NodesPack.X86_64Access

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

open SendMessage (Every)

theorem checked_enter (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .enter) := by
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_beginGroup (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .beginGroup) := by
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial (frame_access o 0 8 (by decide))) ?_
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial (frame_access o 8 8 (by decide))) ?_
  exact .nil

theorem checked_atEnd (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .atEnd) := by
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_count (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .count) := by
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_repeat (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .repeat) := by
  refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_finish (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .finish) := by
  refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

theorem checked_read (o : Start l I R flag code initial) {k : Nat} (fit : k < 16) :
    Every (Authorized l (callerCode initial).Contains) (recordTrace initial l k) := by
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) (cell_access o fit) trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_accepted (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (continueTrace initial true) := by
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial (frame_access o 8 8 (by decide))) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_rejected (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (continueTrace initial false) := by
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_emit (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (emitTrace initial) := by
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

end Discv5.NodesPack.X86_64
