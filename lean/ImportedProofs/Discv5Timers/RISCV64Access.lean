import ImportedProofs.Discv5Timers.RISCV64Addressing

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open SendMessage (Every)

theorem checked_enter (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .enter) := by
  refine .cons (authorize o 0 (by rw [show sitePC base 0 = base from BitVec.add_zero _]; rfl) trivial trivial) ?_
  refine .cons (authorize o 1 rfl trivial (frame_access o 0 8 (by decide))) ?_
  refine .cons (authorize o 2 rfl trivial (frame_access o 8 8 (by decide))) ?_
  refine .cons (authorize o 3 rfl trivial (frame_access o 16 8 (by decide))) ?_
  refine .cons (authorize o 4 rfl trivial (frame_access o 24 8 (by decide))) ?_
  refine .cons (authorize o 5 rfl trivial (frame_access o 32 8 (by decide))) ?_
  refine .cons (authorize o 6 rfl trivial (frame_access o 40 8 (by decide))) ?_
  refine .cons (authorize o 7 rfl trivial (frame_access o 48 8 (by decide))) ?_
  refine .cons (authorize o 8 rfl trivial (frame_access o 56 8 (by decide))) ?_
  refine .cons (authorize o 9 rfl trivial (frame_access o 64 8 (by decide))) ?_
  refine .cons (authorize o 10 rfl trivial (frame_access o 72 8 (by decide))) ?_
  refine .cons (authorize o 11 rfl trivial (frame_access o 80 8 (by decide))) ?_
  refine .cons (authorize o 12 rfl trivial (frame_access o 88 8 (by decide))) ?_
  refine .cons (authorize o 13 rfl trivial (frame_access o 96 8 (by decide))) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 16 rfl (work_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.retire j)) := by
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  exact .nil

theorem checked_nextRequest (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.nextRequest j)) := by
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_checkPing (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .checkPing) := by
  refine .cons (authorize o 33 rfl (deadline_access o 160 (by decide)) trivial) ?_
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  exact .nil

theorem checked_armPing (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .armPing) := by
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial (deadline_access o 160 (by decide))) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  exact .nil

theorem checked_testPeer (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .testPeer) := by
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  exact .nil

theorem checked_ping (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.ping j)) := by
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl trivial trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  exact .nil

theorem checked_allocation (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.allocation j)) := by
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  exact .nil

theorem checked_pending (o : Start p base l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.pending j)) := by
  refine .cons (authorize o 64 rfl trivial trivial) ?_
  refine .cons (authorize o 65 rfl trivial (node_access o lt 108 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 66 rfl trivial trivial) ?_
  refine .cons (authorize o 67 rfl trivial trivial) ?_
  refine .cons (authorize o 68 rfl trivial trivial) ?_
  refine .cons (authorize o 69 rfl trivial (node_access o lt 128 8 (by decide) (by decide))) ?_
  exact .nil

theorem checked_armRefresh (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .armRefresh) := by
  refine .cons (authorize o 73 rfl trivial trivial) ?_
  refine .cons (authorize o 74 rfl trivial trivial) ?_
  refine .cons (authorize o 75 rfl trivial trivial) ?_
  refine .cons (authorize o 76 rfl trivial (deadline_access o 168 (by decide))) ?_
  exact .nil

theorem checked_start (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .start) := by
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  refine .cons (authorize o 78 rfl trivial trivial) ?_
  refine .cons (authorize o 79 rfl trivial trivial) ?_
  exact .nil

theorem checked_lookups (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .lookups) := by
  refine .cons (authorize o 80 rfl trivial trivial) ?_
  refine .cons (authorize o 81 rfl trivial trivial) ?_
  refine .cons (authorize o 82 rfl trivial trivial) ?_
  refine .cons (authorize o 83 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.advance j)) := by
  refine .cons (authorize o 84 rfl trivial trivial) ?_
  refine .cons (authorize o 85 rfl trivial trivial) ?_
  refine .cons (authorize o 86 rfl trivial trivial) ?_
  exact .nil

theorem checked_nextLookup (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.nextLookup j)) := by
  refine .cons (authorize o 87 rfl trivial trivial) ?_
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  refine .cons (authorize o 89 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .leave) := by
  refine .cons (authorize o 90 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 91 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 92 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 93 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 94 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 95 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 96 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 97 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 98 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 99 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 100 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 101 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 102 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 103 rfl trivial trivial) ?_
  refine .cons (authorize o 104 rfl trivial trivial) ?_
  exact .nil

end Discv5.Timers.RISCV64
