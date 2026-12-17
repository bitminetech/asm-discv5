import ImportedProofs.Discv5LookupAdvance.ARM64Addressing
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver l i peers d code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .enter) := by
  refine .cons (authorize o 0 (BitVec.add_zero _).symm trivial (frame_zero o)) ?_
  refine .cons (authorize o 1 rfl trivial trivial) ?_
  refine .cons (authorize o 2 rfl trivial (frame_access o 16 16 (by decide))) ?_
  refine .cons (authorize o 3 rfl trivial (frame_access o 32 16 (by decide))) ?_
  refine .cons (authorize o 4 rfl trivial (frame_access o 48 16 (by decide))) ?_
  refine .cons (authorize o 5 rfl trivial (frame_access o 64 16 (by decide))) ?_
  refine .cons (authorize o 6 rfl trivial (frame_access o 80 16 (by decide))) ?_
  refine .cons (authorize o 7 rfl trivial trivial) ?_
  refine .cons (authorize o 8 rfl trivial trivial) ?_
  refine .cons (authorize o 9 rfl (lookup_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 10 rfl trivial trivial) ?_
  exact .nil

theorem checked_index (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .index) := by
  refine .cons (authorize o 11 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

theorem checked_count (o : Start l i peers d code initial) (pos : Nat) (choice : Bool) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.count pos choice)) := by
  cases choice
  · refine .cons (authorize o 22 rfl (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 23 rfl trivial trivial) ?_
    refine .cons (authorize o 24 rfl trivial trivial) ?_
    refine .cons (authorize o 25 rfl trivial trivial) ?_
    refine .cons (authorize o 26 rfl trivial trivial) ?_
    refine .cons (authorize o 27 rfl trivial trivial) ?_
    refine .cons (authorize o 28 rfl (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 29 rfl trivial trivial) ?_
    refine .cons (authorize o 30 rfl trivial trivial) ?_
    refine .cons (authorize o 31 rfl trivial trivial) ?_
    refine .cons (authorize o 32 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 22 rfl (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 23 rfl trivial trivial) ?_
    refine .cons (authorize o 24 rfl trivial trivial) ?_
    refine .cons (authorize o 25 rfl trivial trivial) ?_
    refine .cons (authorize o 26 rfl trivial trivial) ?_
    refine .cons (authorize o 27 rfl trivial trivial) ?_
    refine .cons (authorize o 28 rfl (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 29 rfl trivial trivial) ?_
    refine .cons (authorize o 30 rfl trivial trivial) ?_
    refine .cons (authorize o 31 rfl trivial trivial) ?_
    refine .cons (authorize o 32 rfl trivial trivial) ?_
    exact .nil

theorem checked_restart (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .restart) := by
  refine .cons (authorize o 22 rfl (lookup_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i peers d code initial) (pos : Nat) (choice : Bool) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.inspect pos choice)) := by
  cases choice
  · refine .cons (authorize o 35 rfl (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 36 rfl trivial trivial) ?_
    refine .cons (authorize o 37 rfl trivial trivial) ?_
    refine .cons (authorize o 38 rfl trivial trivial) ?_
    refine .cons (authorize o 39 rfl trivial trivial) ?_
    refine .cons (authorize o 40 rfl trivial trivial) ?_
    refine .cons (authorize o 41 rfl (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 42 rfl trivial trivial) ?_
    refine .cons (authorize o 43 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 35 rfl (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 36 rfl trivial trivial) ?_
    refine .cons (authorize o 37 rfl trivial trivial) ?_
    refine .cons (authorize o 38 rfl trivial trivial) ?_
    refine .cons (authorize o 39 rfl trivial trivial) ?_
    refine .cons (authorize o 40 rfl trivial trivial) ?_
    refine .cons (authorize o 41 rfl (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 42 rfl trivial trivial) ?_
    refine .cons (authorize o 43 rfl trivial trivial) ?_
    refine .cons (authorize o 44 rfl trivial trivial) ?_
    refine .cons (authorize o 45 rfl trivial trivial) ?_
    exact .nil

theorem checked_prepare (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .prepare) := by
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  exact .nil

theorem checked_result (o : Start l i peers d code initial) (pos : Nat) (choice : Bool) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.result pos choice)) := by
  cases choice
  · refine .cons (authorize o 56 rfl trivial trivial) ?_
    refine .cons (authorize o 61 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 56 rfl trivial trivial) ?_
    refine .cons (authorize o 57 rfl trivial trivial) ?_
    refine .cons (authorize o 58 rfl trivial (flag_access o (slot pos))) ?_
    refine .cons (authorize o 59 rfl trivial trivial) ?_
    refine .cons (authorize o 60 rfl trivial trivial) ?_
    exact .nil

theorem checked_defer (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .defer) := by
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .advance) := by
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  exact .nil

theorem checked_finish (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .finish) := by
  refine .cons (authorize o 35 rfl (lookup_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  refine .cons (authorize o 64 rfl trivial trivial) ?_
  refine .cons (authorize o 65 rfl trivial trivial) ?_
  exact .nil

theorem checked_clear (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .clear) := by
  refine .cons (authorize o 66 rfl trivial (lookup_access o 32 (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .leave) := by
  refine .cons (authorize o 71 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 72 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 73 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 74 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 75 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 76 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  exact .nil

theorem checked_distances (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (lookup_distancesEvents initial.pc) := by
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  refine .cons (authorize o 48 rfl trivial trivial) ?_
  exact .nil

theorem checked_request (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_startEvents initial.pc) := by
  refine .cons (authorize o 53 rfl trivial trivial) ?_
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  exact .nil

theorem checked_done (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (emit_doneEvents initial.pc (lookupArea l i.lookup).base) := by
  refine .cons (authorize o 67 rfl trivial trivial) ?_
  refine .cons (authorize o 68 rfl trivial trivial) ?_
  refine .cons (authorize o 69 rfl (lookup_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  exact .nil

end Discv5.LookupAdvance.ARM64
