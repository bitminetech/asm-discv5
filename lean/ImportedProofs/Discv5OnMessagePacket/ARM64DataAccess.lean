import ImportedProofs.Discv5OnMessagePacket.ARM64StackAccess

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout}
variable {initial s : State}

open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem calls_allowed (entry : SaveEntry initial) (port : Port) :
    Every (Allowed l initial) (callTrace initial.pc port) := by
  cases port with
  | session =>
    refine .cons (authorize entry 7 rfl trivial trivial) ?_
    refine .cons (authorize entry 8 rfl trivial trivial) ?_
    refine .cons (authorize entry 9 rfl trivial trivial) ?_
    refine .cons (authorize entry 10 rfl trivial trivial) ?_
    refine .cons (authorize entry 11 rfl trivial trivial) ?_
    refine .cons (authorize entry 12 rfl trivial trivial) ?_
    exact .nil
  | decrypt =>
    refine .cons (authorize entry 14 rfl trivial trivial) ?_
    refine .cons (authorize entry 15 rfl trivial trivial) ?_
    refine .cons (authorize entry 16 rfl trivial trivial) ?_
    refine .cons (authorize entry 17 rfl trivial trivial) ?_
    refine .cons (authorize entry 18 rfl trivial trivial) ?_
    refine .cons (authorize entry 19 rfl trivial trivial) ?_
    refine .cons (authorize entry 20 rfl trivial trivial) ?_
    refine .cons (authorize entry 21 rfl trivial trivial) ?_
    exact .nil
  | dispatch =>
    refine .cons (authorize entry 26 rfl trivial trivial) ?_
    refine .cons (authorize entry 27 rfl trivial trivial) ?_
    exact .nil
  | probe =>
    refine .cons (authorize entry 29 rfl trivial trivial) ?_
    refine .cons (authorize entry 30 rfl trivial trivial) ?_
    refine .cons (authorize entry 31 rfl trivial trivial) ?_
    refine .cons (authorize entry 32 rfl trivial trivial) ?_
    refine .cons (authorize entry 33 rfl trivial trivial) ?_
    exact .nil
  | allocate =>
    refine .cons (authorize entry 36 rfl trivial trivial) ?_
    refine .cons (authorize entry 37 rfl trivial trivial) ?_
    refine .cons (authorize entry 38 rfl trivial trivial) ?_
    refine .cons (authorize entry 39 rfl trivial trivial) ?_
    refine .cons (authorize entry 40 rfl trivial trivial) ?_
    exact .nil
  | create =>
    refine .cons (authorize entry 41 rfl trivial trivial) ?_
    refine .cons (authorize entry 42 rfl trivial trivial) ?_
    refine .cons (authorize entry 43 rfl trivial trivial) ?_
    refine .cons (authorize entry 44 rfl trivial trivial) ?_
    exact .nil
  | send =>
    refine .cons (authorize entry 45 rfl trivial trivial) ?_
    refine .cons (authorize entry 46 rfl trivial trivial) ?_
    refine .cons (authorize entry 47 rfl trivial trivial) ?_
    exact .nil

theorem update_allowed (entry : SaveEntry initial) (v : l.Valid d) {k : Nat} (h : k < 256) :
    Every (Allowed l initial) (updateEvents initial.pc l.scratch.base (l.slot k).base) := by
  have clock : Operand l initial (some (l.scratch.base + BitVec.ofNat 64 24,8)) := by
    intro j hj
    apply Or.inr
    apply Or.inl
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)
  have stamp : Operand l initial (some ((l.slot k).base + 64,8)) := by
    intro j hj
    have inside := (SendMessage.Layout.field_state v h).1
    exact Or.inr (Or.inr (inside.2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ inside.1 j hj)))
  refine .cons (authorize entry 23 rfl clock trivial) ?_
  refine .cons (authorize entry 24 rfl trivial trivial) ?_
  refine .cons (authorize entry 25 rfl trivial stamp) ?_
  exact .nil

theorem key_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (noSessionTrace initial.pc) := by
  refine .cons (authorize entry 13 rfl trivial trivial) ?_
  exact .nil

theorem tag_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (badTagTrace initial.pc) := by
  refine .cons (authorize entry 22 rfl trivial trivial) ?_
  exact .nil

theorem slot_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (keepSlotTrace initial.pc ++ hasSlotTrace initial.pc) := by
  refine .cons (authorize entry 34 rfl trivial trivial) ?_
  refine .cons (authorize entry 35 rfl trivial trivial) ?_
  exact .nil

theorem join_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) ([mark initial.pc 28]) := by
  refine .cons (authorize entry 28 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnMessagePacket.ARM64
