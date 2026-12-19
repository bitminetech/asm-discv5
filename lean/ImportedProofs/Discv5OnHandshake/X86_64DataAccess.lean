import ImportedProofs.Discv5OnHandshake.AllAccess
import ImportedProofs.Discv5OnHandshake.X86_64StackAccess

namespace Discv5.OnHandshake.X86_64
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

open OnMessagePacket (resumeSP saveDepth marker marker_inside)

theorem calls_allowed (entry : SaveEntry initial)
    (origin : initial.regs.rsp = l.sp) (arch : l.isa = .x86_64)
    (valid : (localStack initial).Valid) (port : Port) :
    Every (Allowed l initial) (callTrace initial.rip l port) := by
  have link : Operand l initial (some (resumeSP l - 8,8)) := by
    rw [resumeSP,saveDepth,arch,← origin]
    exact call_access valid
  cases port with
  | probe =>
    refine .cons (authorize entry 9 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 13 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | decode =>
    refine .cons (authorize entry 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 24 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | equal =>
    refine .cons (authorize entry 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 28 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 30 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | node =>
    refine .cons (authorize entry 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 38 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | verify =>
    refine .cons (authorize entry 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 44 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 45 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 47 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | sender =>
    refine .cons (authorize entry 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 53 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 54 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 55 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | recipient =>
    refine .cons (authorize entry 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 57 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 58 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 59 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | derive =>
    refine .cons (authorize entry 60 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 61 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 62 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 63 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 64 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 65 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | openMessage =>
    refine .cons (authorize entry 68 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 69 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 70 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 71 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 72 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | put =>
    refine .cons (authorize entry 75 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 76 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 77 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 78 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 79 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 80 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | add =>
    refine .cons (authorize entry 84 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 85 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 86 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 87 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil
  | dispatch =>
    refine .cons (authorize entry 88 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 89 rfl (by exact of_decide_eq_true rfl) trivial link) ?_
    exact .nil

theorem scratch_word (v : l.Valid d) (k : Nat) (bound : k + 8 ≤ 23776) :
    Operand l initial (some (l.scratch.base + BitVec.ofNat 64 k,8)) := by
  have room := v.room
  intro j hj
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by omega)

theorem marker_word (v : l.Valid d) {j : Nat} (hj : j < 32) :
    Operand l initial (some ((marker l j).base,8)) := by
  have inside := marker_inside v hj
  intro k hk
  exact .inr (.inr (inside.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ inside.1 _ hk)))

theorem local_permitted (entry : SaveEntry initial) (v : l.Valid d)
    (origin : initial.regs.rsp = l.sp) (arch : l.isa = .x86_64)
    (valid : (localStack initial).Valid) :
    (plan l initial).Permissions (Allowed l initial) := by
  refine ⟨?_,calls_allowed entry origin arch valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,restore_allowed entry valid⟩
  · unfold plan entryTrace
    apply Every.append (prologue_allowed entry valid)
    refine .cons (authorize entry 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 8 rfl (by exact of_decide_eq_true rfl) (scratch_word v 8 (by decide)) trivial) ?_
    exact .nil
  · refine .cons (authorize entry 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 18 rfl (by exact of_decide_eq_true rfl) (scratch_word v 352 (by decide)) trivial) ?_
    refine .cons (authorize entry 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 21 rfl (by exact of_decide_eq_true rfl) trivial (scratch_word v 13536 (by decide))) ?_
    exact .nil
  · refine .cons (authorize entry 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 40 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 41 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 50 rfl (by exact of_decide_eq_true rfl) (scratch_word v 11016 (by decide)) trivial) ?_
    refine .cons (authorize entry 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 66 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 67 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 73 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 74 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · intro j hj
    refine .cons (authorize entry 81 rfl (by exact of_decide_eq_true rfl) trivial (marker_word v hj)) ?_
    exact .nil
  · refine .cons (authorize entry 82 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize entry 83 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

end Discv5.OnHandshake.X86_64
