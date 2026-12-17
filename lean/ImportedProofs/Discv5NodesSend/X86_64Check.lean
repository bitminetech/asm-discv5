import ImportedProofs.Discv5NodesSend.X86_64Access

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Every Covers)

theorem checked_front (o : Start l i r code initial) :
    Every (Authorized l (callerCode initial).Contains)
      ((startTrace initial) ++ (scalarEvents initial.rip (stack initial).base) ++ (headerEvents initial.rip (stack initial).base) ++ [event initial.rip 20]) := by
  rw [startTrace,(setup_cursor initial).2.1]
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
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_round (o : Start l i r code initial) {k : Nat} (fit : k < r.records.length) :
    Every (Authorized l (callerCode initial).Contains)
      ((selectTrace initial.rip) ++ (readTrace initial.rip l.scratch.base (index r k) ++ (recordEvents initial.rip (stack initial).base)) ++ (copyEvents initial.rip (stack initial).base) ++ (nextTrace initial.rip)) := by
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) (cell_access o fit) trivial) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_last (o : Start l i r code initial) :
    Every (Authorized l (callerCode initial).Contains)
      ((selectTrace initial.rip) ++ (replyEvents initial.rip (stack initial).base)) := by
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_end (o : Start l i r code initial) :
    Every (Authorized l (callerCode initial).Contains) (finishTrace initial) := by
  refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.NodesSend.X86_64
