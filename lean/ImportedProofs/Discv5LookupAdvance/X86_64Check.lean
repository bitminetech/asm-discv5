import ImportedProofs.Discv5LookupAdvance.X86_64Addressing
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .enter) := by
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) (lookup_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_index (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .index) := by
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial (index_access o)) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_count (o : Start l i peers d code initial) (pos : Nat) (choice : Bool) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.count pos choice)) := by
  cases choice
  · refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_restart (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .restart) := by
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) (lookup_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i peers d code initial) (pos : Nat) (choice : Bool) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.inspect pos choice)) := by
  cases choice
  · refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) (lookup_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) (flag_access o (slot pos)) trivial) ?_
    refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_prepare (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .prepare) := by
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) (index_access o) trivial) ?_
  refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_result (o : Start l i peers d code initial) (pos : Nat) (choice : Bool) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.result pos choice)) := by
  cases choice
  · refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 53 rfl (by exact of_decide_eq_true rfl) trivial (flag_access o (slot pos))) ?_
    refine .cons (authorize o 54 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 55 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_defer (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .defer) := by
  refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .advance) := by
  refine .cons (authorize o 57 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 58 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_finish (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .finish) := by
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) (lookup_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 59 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_clear (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .clear) := by
  refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) trivial (lookup_access o 32 (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .leave) := by
  refine .cons (authorize o 67 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 68 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 69 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 70 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 71 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 72 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 73 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 74 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

theorem checked_distances (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (lookup_distancesEvents initial.rip (outer l).base) := by
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_request (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_startEvents initial.rip (outer l).base) := by
  refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_done (o : Start l i peers d code initial) :
    Every (Authorized l (callerCode initial).Contains) (emit_doneEvents initial.rip (outer l).base (lookupArea l i.lookup).base) := by
  refine .cons (authorize o 63 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 64 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 65 rfl (by exact of_decide_eq_true rfl) (lookup_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 66 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

end Discv5.LookupAdvance.X86_64
