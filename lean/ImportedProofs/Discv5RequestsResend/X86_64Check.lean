import ImportedProofs.Discv5RequestsResend.X86_64Addressing
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i a code initial) :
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

theorem checked_test (o : Start l i a code initial) (j : Fin 32) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.test j)) := by
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) (slot_access o j.isLt 124 1 (by decide)) trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .advance) := by
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_self (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .self) := by
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_nodeResult (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .nodeResult) := by
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_endpointResult (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l .endpointResult) := by
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_refresh (o : Start l i a code initial) (j : Fin 32) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l (.refresh j)) := by
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) (work_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) trivial (slot_access o j.isLt 128 8 (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start l i a code initial) :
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

theorem checked_node (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (nodeEvents initial.rip (l.sp+8#64)) := by
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_endpoint (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (endpointEvents initial.rip (l.sp+8#64)) := by
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_message (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (messageEvents initial.rip (l.sp+8#64)) := by
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_send (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (sendEvents initial.rip (l.sp+8#64)) := by
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_nonce (o : Start l i a code initial) :
    Every (Authorized l (callerCode initial).Contains) (nonceEvents initial.rip (l.sp+8#64)) := by
  refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil


end Discv5.RequestsResend.X86_64
