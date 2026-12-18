import ImportedProofs.Discv5Timers.X86_64Addressing

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



open SendMessage (Every)

theorem checked_enter (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .enter) := by
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) (work_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.retire j)) := by
  rw [localTrace,o.sp]
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_nextRequest (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.nextRequest j)) := by
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_checkPing (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .checkPing) := by
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) (deadline_access o 160 (by decide)) trivial) ?_
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_armPing (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .armPing) := by
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial (deadline_access o 160 (by decide))) ?_
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_testPeer (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .testPeer) := by
  refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_ping (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.ping j)) := by
  rw [localTrace,o.sp]
  refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 53 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 54 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_allocation (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.allocation j)) := by
  refine .cons (authorize o 55 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_pending (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.pending j)) := by
  refine .cons (authorize o 57 rfl (by exact of_decide_eq_true rfl) trivial (node_access o lt 108 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 58 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 59 rfl (by exact of_decide_eq_true rfl) trivial (node_access o lt 128 8 (by decide) (by decide))) ?_
  exact .nil

theorem checked_armRefresh (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .armRefresh) := by
  refine .cons (authorize o 65 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 66 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 67 rfl (by exact of_decide_eq_true rfl) trivial (deadline_access o 168 (by decide))) ?_
  exact .nil

theorem checked_start (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .start) := by
  rw [localTrace,o.sp]
  refine .cons (authorize o 68 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 69 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 70 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_lookups (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .lookups) := by
  refine .cons (authorize o 71 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 72 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.advance j)) := by
  rw [localTrace,o.sp]
  refine .cons (authorize o 73 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 74 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 75 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_nextLookup (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.nextLookup j)) := by
  refine .cons (authorize o 76 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 77 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 78 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .leave) := by
  refine .cons (authorize o 79 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 80 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 81 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 82 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 83 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 84 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 85 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 86 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.Timers.X86_64
