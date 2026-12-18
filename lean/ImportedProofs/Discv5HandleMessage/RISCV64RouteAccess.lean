import ImportedProofs.Discv5HandleMessage.RISCV64BlockSafety

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem first_test_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (routeTrace base (some .ping)) := by
  refine .cons (authorize entry 75 rfl trivial trivial) ?_
  refine .cons (authorize entry 76 rfl trivial trivial) ?_
  refine .cons (authorize entry 77 rfl trivial trivial) ?_
  exact .nil

theorem test_pong (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (routeTrace base (some .pong)) := by
  apply Every.append (first_test_allowed entry)
  refine .cons (authorize entry 80 rfl trivial trivial) ?_
  refine .cons (authorize entry 81 rfl trivial trivial) ?_
  exact .nil

theorem test_findNode (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (routeTrace base (some .findNode)) := by
  apply Every.append (test_pong entry)
  refine .cons (authorize entry 84 rfl trivial trivial) ?_
  refine .cons (authorize entry 85 rfl trivial trivial) ?_
  exact .nil

theorem test_nodes (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (routeTrace base (some .nodes)) := by
  apply Every.append (test_findNode entry)
  refine .cons (authorize entry 88 rfl trivial trivial) ?_
  refine .cons (authorize entry 89 rfl trivial trivial) ?_
  exact .nil

theorem test_talkReq (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (routeTrace base (some .talkReq)) := by
  apply Every.append (test_nodes entry)
  refine .cons (authorize entry 92 rfl trivial trivial) ?_
  refine .cons (authorize entry 93 rfl trivial trivial) ?_
  exact .nil

theorem handler_allowed (entry : SaveEntry p initial base) (target : Option Handler) :
    Every (Allowed l base initial) (toHandler base target) := by
  cases target with
  | none => exact test_talkReq entry
  | some h =>
    cases h with
    | ping =>
      apply Every.append (first_test_allowed entry)
      refine .cons (authorize entry 78 rfl trivial trivial) ?_
      exact .nil
    | pong =>
      apply Every.append (test_pong entry)
      refine .cons (authorize entry 82 rfl trivial trivial) ?_
      exact .nil
    | findNode =>
      apply Every.append (test_findNode entry)
      refine .cons (authorize entry 86 rfl trivial trivial) ?_
      exact .nil
    | nodes =>
      apply Every.append (test_nodes entry)
      refine .cons (authorize entry 90 rfl trivial trivial) ?_
      exact .nil
    | talkReq =>
      apply Every.append (test_talkReq entry)
      refine .cons (authorize entry 94 rfl trivial trivial) ?_
      exact .nil

theorem return_allowed (entry : SaveEntry p initial base) (h : Handler) :
    Every (Allowed l base initial) (joinTrace base h) := by
  cases h with
  | ping =>
    refine .cons (authorize entry 79 rfl trivial trivial) ?_
    exact .nil
  | pong =>
    refine .cons (authorize entry 83 rfl trivial trivial) ?_
    exact .nil
  | findNode =>
    refine .cons (authorize entry 87 rfl trivial trivial) ?_
    exact .nil
  | nodes =>
    refine .cons (authorize entry 91 rfl trivial trivial) ?_
    exact .nil
  | talkReq =>
    exact .nil

end Discv5.HandleMessage.RISCV64
