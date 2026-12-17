import ImportedProofs.Discv5NodesPack.ARM64Access

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

open SendMessage (Every)

theorem checked_enter (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .enter) := by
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
  exact .nil

theorem checked_beginGroup (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .beginGroup) := by
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  exact .nil

theorem checked_atEnd (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .atEnd) := by
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  exact .nil

theorem checked_count (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .count) := by
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  exact .nil

theorem checked_repeat (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .repeat) := by
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  exact .nil

theorem checked_finish (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial .finish) := by
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 40 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 42 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 43 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 44 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  exact .nil

theorem checked_read (o : Start l I R flag code initial) {k : Nat} (fit : k < 16) :
    Every (Authorized l (callerCode initial).Contains) (recordTrace initial l k) := by
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl (cell_access o fit) trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

theorem checked_accepted (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (continueTrace initial true) := by
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  exact .nil

theorem checked_rejected (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (continueTrace initial false) := by
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  exact .nil

theorem checked_emit (o : Start l I R flag code initial) :
    Every (Authorized l (callerCode initial).Contains) (emitTrace initial) := by
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  exact .nil

end Discv5.NodesPack.ARM64
