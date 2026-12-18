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

theorem checked_check (o : Start l i b allocated code initial) (lt : j < 32) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i (.check j)) := by
  simp only [localTrace,inspectTrace]
  split
  · refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · split
    · refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) (request_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) (request_access o lt 137 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) (request_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      exact .nil

theorem checked_checkRefresh (o : Start l i b allocated code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l.scratch.base l.state i .checkRefresh) := by
  simp only [localTrace,refreshGateTrace]
  split
  · refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) (deadline_access o 168 (by decide)) trivial) ?_
    refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) (deadline_access o 168 (by decide)) trivial) ?_
    refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 63 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 64 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_eligible (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (eligibilityTrace initial.rip (entryAt (l.state+2096) 448 j) (i.peer j)) := by
  simp only [eligibilityTrace]
  split
  · split
    · refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) (node_access o lt 108 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) (node_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) (node_access o lt 108 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      exact .nil
  · refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_preference (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode initial).Contains) (preferenceTrace initial.rip (l.state+2096) i j) := by
  unfold preferenceTrace
  cases win : oldest i j with
  | none =>
    refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  | some k =>
    have prev := Nat.lt_trans (selected_first win).1 lt
    dsimp only
    split
    · refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) (node_access o prev 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
      refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) (node_access o prev 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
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
  · refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

end Discv5.Timers.X86_64
