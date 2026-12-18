import ImportedProofs.Discv5Timers.ARM64Addressing

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

open SendMessage (Every)

theorem checked_enter (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .enter) := by
  refine .cons (authorize o 0 (BitVec.add_zero _).symm trivial (frame_zero o)) ?_
  refine .cons (authorize o 1 rfl trivial trivial) ?_
  refine .cons (authorize o 2 rfl trivial (frame_access o 16 16 (by decide))) ?_
  refine .cons (authorize o 3 rfl trivial (frame_access o 32 16 (by decide))) ?_
  refine .cons (authorize o 4 rfl trivial (frame_access o 48 16 (by decide))) ?_
  refine .cons (authorize o 5 rfl trivial (frame_access o 64 16 (by decide))) ?_
  refine .cons (authorize o 6 rfl trivial (frame_access o 80 16 (by decide))) ?_
  refine .cons (authorize o 7 rfl trivial trivial) ?_
  refine .cons (authorize o 8 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 9 rfl (work_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 10 rfl trivial trivial) ?_
  refine .cons (authorize o 11 rfl trivial trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.retire j)) := by
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  exact .nil

theorem checked_nextRequest (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.nextRequest j)) := by
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  exact .nil

theorem checked_checkPing (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .checkPing) := by
  refine .cons (authorize o 30 rfl (deadline_access o 160 (by decide)) trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_armPing (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .armPing) := by
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  refine .cons (authorize o 34 rfl trivial (deadline_access o 160 (by decide))) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  exact .nil

theorem checked_testPeer (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .testPeer) := by
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  exact .nil

theorem checked_ping (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.ping j)) := by
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl trivial trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  exact .nil

theorem checked_allocation (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.allocation j)) := by
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  exact .nil

theorem checked_pending (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.pending j)) := by
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  refine .cons (authorize o 63 rfl trivial (node_access o lt 108 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 64 rfl trivial trivial) ?_
  refine .cons (authorize o 65 rfl trivial trivial) ?_
  refine .cons (authorize o 66 rfl trivial (node_access o lt 128 8 (by decide) (by decide))) ?_
  exact .nil

theorem checked_armRefresh (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .armRefresh) := by
  refine .cons (authorize o 71 rfl trivial trivial) ?_
  refine .cons (authorize o 72 rfl trivial trivial) ?_
  refine .cons (authorize o 73 rfl trivial trivial) ?_
  refine .cons (authorize o 74 rfl trivial trivial) ?_
  refine .cons (authorize o 75 rfl trivial trivial) ?_
  refine .cons (authorize o 76 rfl trivial (deadline_access o 168 (by decide))) ?_
  exact .nil

theorem checked_start (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .start) := by
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  refine .cons (authorize o 78 rfl trivial trivial) ?_
  refine .cons (authorize o 79 rfl trivial trivial) ?_
  exact .nil

theorem checked_lookups (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .lookups) := by
  refine .cons (authorize o 80 rfl trivial trivial) ?_
  refine .cons (authorize o 81 rfl trivial trivial) ?_
  refine .cons (authorize o 82 rfl trivial trivial) ?_
  refine .cons (authorize o 83 rfl trivial trivial) ?_
  refine .cons (authorize o 84 rfl trivial trivial) ?_
  refine .cons (authorize o 85 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.advance j)) := by
  refine .cons (authorize o 86 rfl trivial trivial) ?_
  refine .cons (authorize o 87 rfl trivial trivial) ?_
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  exact .nil

theorem checked_nextLookup (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.nextLookup j)) := by
  refine .cons (authorize o 89 rfl trivial trivial) ?_
  refine .cons (authorize o 90 rfl trivial trivial) ?_
  refine .cons (authorize o 91 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .leave) := by
  refine .cons (authorize o 92 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 93 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 94 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 95 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 96 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 97 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 98 rfl trivial trivial) ?_
  exact .nil

end Discv5.Timers.ARM64
