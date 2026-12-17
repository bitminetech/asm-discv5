import ImportedProofs.Discv5RequestStart.ARM64Addressing
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .enter) := by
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
  refine .cons (authorize o 12 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  exact .nil

theorem checked_test (o : Start l i a code initial) (j : Fin 32) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.test j.val)) := by
  refine .cons (authorize o 19 rfl (slot_access o j.isLt 124 1 (by decide)) trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .advance) := by
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  exact .nil

theorem checked_full (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .full) := by
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 64 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 65 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 66 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 67 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 68 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 69 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  exact .nil

theorem checked_found (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .found) := by
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  refine .cons (authorize o 64 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 65 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 66 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 67 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 68 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 69 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  exact .nil

theorem checked_fill (o : Start l i a code initial) (j : Fin 32) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.fill j)) := by
  refine .cons (authorize o 33 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 34 rfl (counter_access o) trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial (counter_access o)) ?_
  refine .cons (authorize o 37 rfl trivial (slot_access o j.isLt 104 8 (by decide))) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial (slot_access o j.isLt 124 1 (by decide))) ?_
  refine .cons (authorize o 40 rfl trivial (slot_access o j.isLt 125 1 (by decide))) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial (slot_access o j.isLt 126 1 (by decide))) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  refine .cons (authorize o 44 rfl trivial (slot_access o j.isLt 127 1 (by decide))) ?_
  refine .cons (authorize o 45 rfl (work_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl trivial (slot_access o j.isLt 128 8 (by decide))) ?_
  refine .cons (authorize o 48 rfl trivial (slot_access o j.isLt 136 1 (by decide))) ?_
  refine .cons (authorize o 49 rfl trivial (slot_access o j.isLt 140 4 (by decide))) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  refine .cons (authorize o 51 rfl trivial (slot_access o j.isLt 144 2 (by decide))) ?_
  exact .nil

theorem checked_clear (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (clearEvents initial.pc) := by
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  exact .nil

theorem checked_node (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (nodeEvents initial.pc) := by
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_message (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (messageEvents initial.pc) := by
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  refine .cons (authorize o 53 rfl trivial trivial) ?_
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  exact .nil

theorem checked_send (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (sendEvents initial.pc) := by
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  exact .nil

theorem checked_nonce (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (nonceEvents initial.pc) := by
  refine .cons (authorize o 59 rfl trivial trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  exact .nil


end Discv5.RequestStart.ARM64
