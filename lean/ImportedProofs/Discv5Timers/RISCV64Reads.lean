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

theorem checked_check (o : Start p base l i b allocated code initial) (lt : j < 32) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.check j)) := by
  simp only [localTrace,inspectTrace]
  split
  · refine .cons (authorize o 21 rfl (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 22 rfl trivial trivial) ?_
    exact .nil
  · split
    · refine .cons (authorize o 21 rfl (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 22 rfl trivial trivial) ?_
      refine .cons (authorize o 23 rfl (request_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 24 rfl trivial trivial) ?_
      refine .cons (authorize o 25 rfl (request_access o lt 137 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 26 rfl trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 21 rfl (request_access o lt 124 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 22 rfl trivial trivial) ?_
      refine .cons (authorize o 23 rfl (request_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 24 rfl trivial trivial) ?_
      exact .nil

theorem checked_checkRefresh (o : Start p base l i b allocated code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i .checkRefresh) := by
  simp only [localTrace,refreshGateTrace]
  split
  · refine .cons (authorize o 70 rfl (deadline_access o 168 (by decide)) trivial) ?_
    refine .cons (authorize o 71 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 70 rfl (deadline_access o 168 (by decide)) trivial) ?_
    refine .cons (authorize o 71 rfl trivial trivial) ?_
    refine .cons (authorize o 72 rfl trivial trivial) ?_
    exact .nil

theorem checked_eligible (o : Start p base l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode base).Contains) (eligibilityTrace base (entryAt (l.state+2096) 448 j) (i.peer j)) := by
  simp only [eligibilityTrace]
  split
  · split
    · refine .cons (authorize o 42 rfl (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 43 rfl trivial trivial) ?_
      refine .cons (authorize o 44 rfl trivial trivial) ?_
      refine .cons (authorize o 45 rfl (node_access o lt 108 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 46 rfl trivial trivial) ?_
      refine .cons (authorize o 47 rfl (node_access o lt 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 48 rfl trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 42 rfl (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 43 rfl trivial trivial) ?_
      refine .cons (authorize o 44 rfl trivial trivial) ?_
      refine .cons (authorize o 45 rfl (node_access o lt 108 1 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 46 rfl trivial trivial) ?_
      exact .nil
  · refine .cons (authorize o 42 rfl (node_access o lt 104 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 43 rfl trivial trivial) ?_
    refine .cons (authorize o 44 rfl trivial trivial) ?_
    exact .nil

theorem checked_preference (o : Start p base l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode base).Contains) (preferenceTrace base (l.state+2096) i j) := by
  unfold preferenceTrace
  cases win : oldest i j with
  | none =>
    refine .cons (authorize o 49 rfl trivial trivial) ?_
    refine .cons (authorize o 52 rfl trivial trivial) ?_
    exact .nil
  | some k =>
    have prev := Nat.lt_trans (selected_first win).1 lt
    dsimp only
    split
    · refine .cons (authorize o 49 rfl trivial trivial) ?_
      refine .cons (authorize o 50 rfl (node_access o prev 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 51 rfl trivial trivial) ?_
      refine .cons (authorize o 52 rfl trivial trivial) ?_
      exact .nil
    · refine .cons (authorize o 49 rfl trivial trivial) ?_
      refine .cons (authorize o 50 rfl (node_access o prev 128 8 (by decide) (by decide)) trivial) ?_
      refine .cons (authorize o 51 rfl trivial trivial) ?_
      exact .nil

theorem checked_scan (o : Start p base l i b allocated code initial) (lt : j < NodeFind.slotCount) :
    Every (Authorized l (callerCode base).Contains) (localTrace initial base l.scratch.base l.state i (.scan j)) := by
  unfold localTrace scanTrace
  apply SendMessage.Every.append
  · unfold seekTrace
    dsimp only
    split
    · exact (checked_eligible (i := i) o lt).append (checked_preference o lt)
    · exact checked_eligible o lt
  · refine .cons (authorize o 53 rfl trivial trivial) ?_
    refine .cons (authorize o 54 rfl trivial trivial) ?_
    refine .cons (authorize o 55 rfl trivial trivial) ?_
    exact .nil

end Discv5.Timers.RISCV64
