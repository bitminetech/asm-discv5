import ImportedProofs.Discv5SendMessage.ARM64Guarded

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)

variable {initial : State} {c : Context l i code}

private theorem frame_zero (o : Origin c initial) :
    Operand l (some ((stack initial).base,16)) := by
  have h := stack_access o 96 0 16 (by decide) (by decide) (by decide)
  rw [show ∀ x : Address, x + BitVec.ofNat 64 0 = x from fun x => BitVec.add_zero x] at h
  exact h

theorem front_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (frontLabels initial.pc l initial) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 0 (BitVec.add_zero _).symm trivial (frame_zero o)) ?_
    refine .cons (authorize o 1 rfl trivial trivial) ?_
    refine .cons (authorize o 2 rfl trivial (stack_access o 96 16 16 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 3 rfl trivial (stack_access o 96 32 16 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 4 rfl trivial (stack_access o 96 48 16 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 5 rfl trivial (stack_access o 96 64 16 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 6 rfl trivial (stack_access o 96 80 16 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 7 rfl trivial trivial) ?_
    refine .cons (authorize o 8 rfl trivial trivial) ?_
    refine .cons (authorize o 9 rfl trivial trivial) ?_
    refine .cons (authorize o 10 rfl (scratch_operand o.v 8 (by decide)) trivial) ?_
    refine .cons (authorize o 11 rfl trivial trivial) ?_
    refine .cons (authorize o 12 rfl trivial trivial) ?_
    refine .cons (authorize o 13 rfl trivial trivial) ?_
    refine .cons (authorize o 14 rfl trivial (scratch_field o.v 1200 32 (by decide))) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 15 rfl trivial trivial) ?_
    refine .cons (authorize o 16 rfl trivial trivial) ?_
    refine .cons (authorize o 17 rfl trivial trivial) ?_
    refine .cons (authorize o 18 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 19 rfl trivial trivial) ?_
    refine .cons (authorize o 20 rfl trivial trivial) ?_
    refine .cons (authorize o 21 rfl trivial trivial) ?_
    refine .cons (authorize o 22 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 23 rfl trivial trivial) ?_
    refine .cons (authorize o 24 rfl trivial trivial) ?_
    refine .cons (authorize o 25 rfl trivial trivial) ?_
    refine .cons (authorize o 26 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 27 rfl trivial trivial) ?_
    refine .cons (authorize o 28 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem hit_inspected (o : Origin c initial) (bound : j < 256) :
    Every (Inspected l (callerCode initial).Contains) (sessionLabels initial.pc l j) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 29 rfl (sequence_operand o.v bound) trivial) ?_
    refine .cons (authorize o 30 rfl trivial trivial) ?_
    refine .cons (authorize o 31 rfl trivial (sequence_operand o.v bound)) ?_
    refine .cons (authorize o 32 rfl (scratch_operand o.v 24 (by decide)) trivial) ?_
    refine .cons (authorize o 33 rfl trivial trivial) ?_
    refine .cons (authorize o 34 rfl trivial (stamp_operand o.v bound)) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 35 rfl trivial trivial) ?_
    refine .cons (authorize o 36 rfl trivial trivial) ?_
    refine .cons (authorize o 37 rfl trivial trivial) ?_
    refine .cons (authorize o 38 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 39 rfl trivial trivial) ?_
    refine .cons (authorize o 40 rfl trivial trivial) ?_
    refine .cons (authorize o 41 rfl trivial trivial) ?_
    refine .cons (authorize o 42 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 43 rfl trivial trivial) ?_
    refine .cons (authorize o 44 rfl trivial trivial) ?_
    refine .cons (authorize o 45 rfl trivial trivial) ?_
    refine .cons (authorize o 46 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem miss_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (probeLabels initial.pc l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 47 rfl trivial trivial) ?_
    refine .cons (authorize o 48 rfl trivial trivial) ?_
    refine .cons (authorize o 49 rfl trivial trivial) ?_
    refine .cons (authorize o 50 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 51 rfl trivial trivial) ?_
    refine .cons (authorize o 52 rfl trivial trivial) ?_
    refine .cons (authorize o 53 rfl trivial trivial) ?_
    refine .cons (authorize o 54 rfl trivial trivial) ?_
    refine .cons (authorize o 55 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 56 rfl trivial trivial) ?_
    refine .cons (authorize o 57 rfl trivial trivial) ?_
    refine .cons (authorize o 58 rfl trivial trivial) ?_
    refine .cons (authorize o 59 rfl trivial (scratch_field o.v 13096 16 (by decide))) ?_
    refine .cons (authorize o 60 rfl trivial trivial) ?_
    refine .cons (authorize o 61 rfl trivial (scratch_field o.v 13096 0 (by decide))) ?_
    refine .cons (authorize o 62 rfl trivial trivial) ?_
    refine .cons (authorize o 63 rfl trivial (scratch_field o.v 13096 8 (by decide))) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 64 rfl trivial trivial) ?_
    refine .cons (authorize o 65 rfl trivial trivial) ?_
    refine .cons (authorize o 66 rfl trivial trivial) ?_
    refine .cons (authorize o 67 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 68 rfl trivial trivial) ?_
    refine .cons (authorize o 69 rfl trivial trivial) ?_
    refine .cons (authorize o 70 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem encoder_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (encodeLabels initial.pc l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 71 rfl trivial trivial) ?_
    refine .cons (authorize o 72 rfl trivial trivial) ?_
    refine .cons (authorize o 73 rfl trivial (scratch_field o.v 6776 16 (by decide))) ?_
    refine .cons (authorize o 74 rfl trivial trivial) ?_
    refine .cons (authorize o 75 rfl trivial (scratch_field o.v 6776 0 (by decide))) ?_
    refine .cons (authorize o 76 rfl trivial trivial) ?_
    refine .cons (authorize o 77 rfl trivial (scratch_field o.v 6776 8 (by decide))) ?_
    refine .cons (authorize o 78 rfl trivial trivial) ?_
    refine .cons (authorize o 79 rfl trivial trivial) ?_
    refine .cons (authorize o 80 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 81 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem queue_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (sendLabels initial.pc) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 82 rfl trivial trivial) ?_
    refine .cons (authorize o 83 rfl trivial trivial) ?_
    refine .cons (authorize o 84 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  exact .nil

theorem exit_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) ([.body (returnTrace initial)]) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 85 rfl trivial trivial) ?_
    refine .cons (authorize o 86 rfl (stack_access o 96 80 16 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 87 rfl (stack_access o 96 64 16 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 88 rfl (stack_access o 96 48 16 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 89 rfl (stack_access o 96 32 16 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 90 rfl (stack_access o 96 16 16 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 91 rfl (frame_zero o) trivial) ?_
    refine .cons (authorize o 92 rfl trivial trivial) ?_
    exact .nil
  exact .nil

end Discv5.SendMessage.ARM64
