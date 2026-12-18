import ImportedProofs.Discv5HandleMessage.X86_64BlockSafety

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem first_test_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.rip (some .ping)) := by
  refine .cons (authorize entry 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 53 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem test_pong (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.rip (some .pong)) := by
  apply Every.append (first_test_allowed entry)
  refine .cons (authorize entry 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 57 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem test_findNode (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.rip (some .findNode)) := by
  apply Every.append (test_pong entry)
  refine .cons (authorize entry 60 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 61 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem test_nodes (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.rip (some .nodes)) := by
  apply Every.append (test_findNode entry)
  refine .cons (authorize entry 64 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 65 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem test_talkReq (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.rip (some .talkReq)) := by
  apply Every.append (test_nodes entry)
  refine .cons (authorize entry 68 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 69 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem handler_allowed (entry : SaveEntry initial) (valid : (localStack initial).Valid) (target : Option Handler) :
    Every (Allowed l initial) (toHandler initial target) := by
  cases target with
  | none => exact test_talkReq entry
  | some h =>
    cases h with
    | ping =>
      apply Every.append (first_test_allowed entry)
      refine .cons (authorize entry 54 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
      exact .nil
    | pong =>
      apply Every.append (test_pong entry)
      refine .cons (authorize entry 58 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
      exact .nil
    | findNode =>
      apply Every.append (test_findNode entry)
      refine .cons (authorize entry 62 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
      exact .nil
    | nodes =>
      apply Every.append (test_nodes entry)
      refine .cons (authorize entry 66 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
      exact .nil
    | talkReq =>
      apply Every.append (test_talkReq entry)
      refine .cons (authorize entry 70 rfl (by exact of_decide_eq_true rfl) trivial (call_access valid)) ?_
      exact .nil

theorem return_allowed (entry : SaveEntry initial) (h : Handler) :
    Every (Allowed l initial) (joinTrace initial.rip h) := by
  cases h with
  | ping =>
    refine .cons (authorize entry 55 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  | pong =>
    refine .cons (authorize entry 59 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  | findNode =>
    refine .cons (authorize entry 63 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  | nodes =>
    refine .cons (authorize entry 67 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  | talkReq =>
    exact .nil

end Discv5.HandleMessage.X86_64
