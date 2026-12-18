import ImportedProofs.Discv5HandleMessage.ARM64BlockSafety

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem first_test_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.pc (some .ping)) := by
  refine .cons (authorize entry 62 rfl trivial trivial) ?_
  refine .cons (authorize entry 63 rfl trivial trivial) ?_
  refine .cons (authorize entry 64 rfl trivial trivial) ?_
  exact .nil

theorem test_pong (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.pc (some .pong)) := by
  apply Every.append (first_test_allowed entry)
  refine .cons (authorize entry 67 rfl trivial trivial) ?_
  refine .cons (authorize entry 68 rfl trivial trivial) ?_
  exact .nil

theorem test_findNode (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.pc (some .findNode)) := by
  apply Every.append (test_pong entry)
  refine .cons (authorize entry 71 rfl trivial trivial) ?_
  refine .cons (authorize entry 72 rfl trivial trivial) ?_
  exact .nil

theorem test_nodes (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.pc (some .nodes)) := by
  apply Every.append (test_findNode entry)
  refine .cons (authorize entry 75 rfl trivial trivial) ?_
  refine .cons (authorize entry 76 rfl trivial trivial) ?_
  exact .nil

theorem test_talkReq (entry : SaveEntry initial) :
    Every (Allowed l initial) (routeTrace initial.pc (some .talkReq)) := by
  apply Every.append (test_nodes entry)
  refine .cons (authorize entry 79 rfl trivial trivial) ?_
  refine .cons (authorize entry 80 rfl trivial trivial) ?_
  exact .nil

theorem handler_allowed (entry : SaveEntry initial) (target : Option Handler) :
    Every (Allowed l initial) (toHandler initial target) := by
  cases target with
  | none => exact test_talkReq entry
  | some h =>
    cases h with
    | ping =>
      apply Every.append (first_test_allowed entry)
      refine .cons (authorize entry 65 rfl trivial trivial) ?_
      exact .nil
    | pong =>
      apply Every.append (test_pong entry)
      refine .cons (authorize entry 69 rfl trivial trivial) ?_
      exact .nil
    | findNode =>
      apply Every.append (test_findNode entry)
      refine .cons (authorize entry 73 rfl trivial trivial) ?_
      exact .nil
    | nodes =>
      apply Every.append (test_nodes entry)
      refine .cons (authorize entry 77 rfl trivial trivial) ?_
      exact .nil
    | talkReq =>
      apply Every.append (test_talkReq entry)
      refine .cons (authorize entry 81 rfl trivial trivial) ?_
      exact .nil

theorem return_allowed (entry : SaveEntry initial) (h : Handler) :
    Every (Allowed l initial) (joinTrace initial.pc h) := by
  cases h with
  | ping =>
    refine .cons (authorize entry 66 rfl trivial trivial) ?_
    exact .nil
  | pong =>
    refine .cons (authorize entry 70 rfl trivial trivial) ?_
    exact .nil
  | findNode =>
    refine .cons (authorize entry 74 rfl trivial trivial) ?_
    exact .nil
  | nodes =>
    refine .cons (authorize entry 78 rfl trivial trivial) ?_
    exact .nil
  | talkReq =>
    exact .nil

end Discv5.HandleMessage.ARM64
