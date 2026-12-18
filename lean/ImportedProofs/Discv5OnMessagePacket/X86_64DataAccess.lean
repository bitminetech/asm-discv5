import ImportedProofs.Discv5OnMessagePacket.X86_64StackAccess

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout}
variable {initial s : Cpu}

open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem calls_allowed (entry : SaveEntry initial)
    (origin : initial.regs.rsp = l.sp) (arch : l.isa = .x86_64)
    (valid : (localStack initial).Valid) (port : Port) :
    Every (Allowed l initial) (callTrace initial.rip l port) := by
  have link : Operand l initial (some (resumeSP l - 8,8)) := by
    rw [resumeSP,saveDepth,arch,← origin]
    exact call_access valid
  cases port with
  | session =>
    refine .cons (authorize entry 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 9 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 12 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | decrypt =>
    refine .cons (authorize entry 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 20 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | dispatch =>
    refine .cons (authorize entry 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 27 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | probe =>
    refine .cons (authorize entry 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 30 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 33 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | allocate =>
    refine .cons (authorize entry 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 41 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | create =>
    refine .cons (authorize entry 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 44 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 45 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | send =>
    refine .cons (authorize entry 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 47 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 48 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil

theorem update_allowed (entry : SaveEntry initial) (v : l.Valid d) {k : Nat} (h : k < 256) :
    Every (Allowed l initial) (updateEvents initial.rip l.scratch.base (l.slot k).base) := by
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
  refine .cons (authorize entry 23 rfl (by exact of_decide_eq_true rfl) clock trivial) ?_
  refine .cons (authorize entry 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 25 rfl (by exact of_decide_eq_true rfl) trivial stamp) ?_
  exact .nil

theorem key_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (noSessionTrace initial.rip) := by
  refine .cons (authorize entry 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem tag_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (badTagTrace initial.rip) := by
  refine .cons (authorize entry 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem slot_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) (keepSlotTrace initial.rip ++ hasSlotTrace initial.rip) := by
  refine .cons (authorize entry 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize entry 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem join_allowed (entry : SaveEntry initial) :
    Every (Allowed l initial) ([event initial.rip 28]) := by
  refine .cons (authorize entry 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

end Discv5.OnMessagePacket.X86_64
