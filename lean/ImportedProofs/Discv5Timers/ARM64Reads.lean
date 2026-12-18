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

theorem checked_check (o : Start l i b allocated code initial) (lt : j < 32) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.check j)) := by
  simp only [localTrace,inspectTrace]
  split
  · refine .cons (authorize o 16 rfl (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 17 rfl trivial trivial) ?_
    exact .nil
  · split
    · refine .cons (authorize o 16 rfl (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 17 rfl trivial trivial) ?_
      refine .cons (authorize o 18 rfl (request_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 19 rfl trivial trivial) ?_
      refine .cons (authorize o 20 rfl trivial trivial) ?_
      refine .cons (authorize o 21 rfl (request_access o lt 137 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 22 rfl trivial trivial) ?_
      refine .cons (authorize o 23 rfl trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 16 rfl (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 17 rfl trivial trivial) ?_
      refine .cons (authorize o 18 rfl (request_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 19 rfl trivial trivial) ?_
      refine .cons (authorize o 20 rfl trivial trivial) ?_
      exact .nil

theorem checked_checkRefresh (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .checkRefresh) := by
  simp only [localTrace,refreshGateTrace]
  split
  · refine .cons (authorize o 67 rfl (deadline_access o 168 (by decide)) trivial) ?_
    refine .cons (authorize o 68 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 67 rfl (deadline_access o 168 (by decide)) trivial) ?_
    refine .cons (authorize o 68 rfl trivial trivial) ?_
    refine .cons (authorize o 69 rfl trivial trivial) ?_
    refine .cons (authorize o 70 rfl trivial trivial) ?_
    exact .nil

theorem checked_eligible (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (eligibilityTrace initial.pc (entryAt (l.state+2096) 448 j) (i.peer j)) := by
  simp only [eligibilityTrace]
  split
  · split
    · refine .cons (authorize o 38 rfl (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 39 rfl trivial trivial) ?_
      refine .cons (authorize o 40 rfl trivial trivial) ?_
      refine .cons (authorize o 41 rfl (node_access o lt 108 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 42 rfl trivial trivial) ?_
      refine .cons (authorize o 43 rfl (node_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 44 rfl trivial trivial) ?_
      refine .cons (authorize o 45 rfl trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 38 rfl (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 39 rfl trivial trivial) ?_
      refine .cons (authorize o 40 rfl trivial trivial) ?_
      refine .cons (authorize o 41 rfl (node_access o lt 108 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 42 rfl trivial trivial) ?_
      exact .nil
  · refine .cons (authorize o 38 rfl (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 39 rfl trivial trivial) ?_
    refine .cons (authorize o 40 rfl trivial trivial) ?_
    exact .nil

theorem checked_preference (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (preferenceTrace initial.pc (l.state+2096) i j) := by
  unfold preferenceTrace
  cases win : oldest i j with
  | none =>
    refine .cons (authorize o 46 rfl trivial trivial) ?_
    refine .cons (authorize o 50 rfl trivial trivial) ?_
    exact .nil
  | some k =>
    have prev := Nat.lt_trans (selected_first win).1 lt
    dsimp only
    split
    · refine .cons (authorize o 46 rfl trivial trivial) ?_
      refine .cons (authorize o 47 rfl (node_access o prev 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 48 rfl trivial trivial) ?_
      refine .cons (authorize o 49 rfl trivial trivial) ?_
      refine .cons (authorize o 50 rfl trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 46 rfl trivial trivial) ?_
      refine .cons (authorize o 47 rfl (node_access o prev 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 48 rfl trivial trivial) ?_
      refine .cons (authorize o 49 rfl trivial trivial) ?_
      exact .nil

theorem checked_scan (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.scan j)) := by
  unfold localTrace scanTrace
  apply SendMessage.Every.append
  · unfold seekTrace
    dsimp only
    split
    · exact (checked_eligible (i := i) o lt).append (checked_preference o lt)
    · exact checked_eligible o lt
  · refine .cons (authorize o 51 rfl trivial trivial) ?_
    refine .cons (authorize o 52 rfl trivial trivial) ?_
    refine .cons (authorize o 53 rfl trivial trivial) ?_
    exact .nil

end Discv5.Timers.ARM64
