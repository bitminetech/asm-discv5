import ImportedProofs.Discv5RequestEnd.X86_64Addressing
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open SendMessage (Every)

theorem checked_enter (o : Start l i book d code initial) :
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
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial (request_access o 124 (by decide))) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) (request_access o 126 (by decide)) trivial) ?_
  exact .nil

theorem checked_dispatch (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .dispatch) := by
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_find (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (node_findEvents initial.rip (top l)) := by
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_check (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .check) := by
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_capture (o : Start l i book d code initial) (small : n < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.capture n)) := by
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 108 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_good (o : Start l i book d code initial) (small : n < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.good n)) := by
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 106 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 107 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_bad (o : Start l i book d code initial) (small : n < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.bad n)) := by
  simp only [localTrace,dismissalTrace]
  split
  · refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) (peer_access o small 107 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 107 1 (by decide) (by decide))) ?_
    refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) (work_access o 24 (by decide)) trivial) ?_
    refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 128 8 (by decide) (by decide))) ?_
    refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) (peer_access o small 106 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) (peer_access o small 107 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 107 1 (by decide) (by decide))) ?_
    refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) (work_access o 24 (by decide)) trivial) ?_
    refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial (peer_access o small 128 8 (by decide) (by decide))) ?_
    refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) (peer_access o small 106 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_remove (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (node_removeEvents initial.rip (top l)) := by
  refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_removed (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .removed) := by
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_lookup (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .lookup) := by
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_locate (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .locate) := by
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) (request_access o 127 (by decide)) trivial) ?_
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) (lookup_access o i.lookup.lookup) trivial) ?_
  refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_search (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (candidate_findEvents initial.rip (top l)) := by
  refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_found (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .found) := by
  refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_respond (o : Start l i book d code initial) (within : InRange i (.body (.respond n))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.respond n)) := by
  refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 53 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 54 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 55 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial (answer_access o within)) ?_
  exact .nil

theorem checked_advance (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (lookup_advanceEvents initial.rip (top l)) := by
  refine .cons (authorize o 57 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 58 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 59 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_leave (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .leave) := by
  refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 63 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 64 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 65 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 66 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 67 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.RequestEnd.X86_64
