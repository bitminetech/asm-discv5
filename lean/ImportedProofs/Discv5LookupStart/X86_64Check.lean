import ImportedProofs.Discv5LookupStart.X86_64Addressing
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open SendMessage (Every)

theorem checked_enter (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .enter) := by
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i book d code initial) (k : Fin 4) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.inspect k.val)) := by
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) (lookup_access o k) trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .advance) := by
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_done (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (emit_doneEvents initial.rip (top l)) := by
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_full (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .full) := by
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_clear (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (zeroEvents initial.rip (top l)) := by
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_copy (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (copyEvents initial.rip (top l)) := by
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_activate (o : Start l i book d code initial) (k : Fin 4) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.activate k)) := by
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial (lookup_access o k)) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_member (o : Start l i book d code initial) (bound : n < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.member n)) := by
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) (marker_access o bound) trivial) ?_
  refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_insert (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (candidate_insertEvents initial.rip (top l)) := by
  refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_step (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .step) := by
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_launch (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (lookup_advanceEvents initial.rip (top l)) := by
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_leave (o : Start l i book d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .leave) := by
  refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.LookupStart.X86_64
