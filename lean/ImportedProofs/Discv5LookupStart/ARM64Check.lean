import ImportedProofs.Discv5LookupStart.ARM64Addressing
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open SendMessage (Every)

theorem checked_enter (o : Start l i book d code initial) :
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
  refine .cons (authorize o 9 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 10 rfl trivial trivial) ?_
  refine .cons (authorize o 11 rfl trivial trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i book d code initial) (k : Fin 4) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.inspect k.val)) := by
  refine .cons (authorize o 16 rfl (lookup_access o k) trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .advance) := by
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  exact .nil

theorem checked_done (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (emit_doneEvents initial.pc) := by
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  exact .nil

theorem checked_full (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .full) := by
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  exact .nil

theorem checked_clear (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (zeroEvents initial.pc) := by
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  exact .nil

theorem checked_copy (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (copyEvents initial.pc) := by
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_activate (o : Start l i book d code initial) (k : Fin 4) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.activate k)) := by
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  refine .cons (authorize o 34 rfl trivial (lookup_access o k)) ?_
  refine .cons (authorize o 35 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  exact .nil

theorem checked_member (o : Start l i book d code initial) (bound : n < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.member n)) := by
  refine .cons (authorize o 38 rfl (marker_access o bound) trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  exact .nil

theorem checked_insert (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (candidate_insertEvents initial.pc) := by
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  exact .nil

theorem checked_step (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .step) := by
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  exact .nil

theorem checked_launch (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (lookup_advanceEvents initial.pc) := by
  refine .cons (authorize o 48 rfl trivial trivial) ?_
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .leave) := by
  refine .cons (authorize o 51 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 52 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 53 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 54 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 55 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 56 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  exact .nil

end Discv5.LookupStart.ARM64
