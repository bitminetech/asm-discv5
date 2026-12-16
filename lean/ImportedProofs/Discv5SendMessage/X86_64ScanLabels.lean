import ImportedProofs.Discv5SendMessage.X86_64Guarded

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)

variable {initial : Cpu} {c : Context l i code}

private theorem spill_zero (o : Origin c initial) :
    Operand l (some ((spillsArea l).base,8)) := by
  unfold spillsArea
  rw [o.sp]
  exact spill_access o 72 (by decide)

private theorem link_read (o : Origin c initial) :
    Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  rw [show ∀ x : Address, x - BitVec.ofNat 64 0 = x from fun x => BitVec.sub_zero x] at h
  exact h

theorem front_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (frontLabels initial.rip l initial) := by
  refine .cons ?_ ?_
  ·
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
    refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) (scratch_operand o.v 8 (by decide)) trivial) ?_
    refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 1200 32 (by decide))) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  exact .nil

theorem hit_inspected (o : Origin c initial) (bound : j < 256) :
    Every (Inspected l (callerCode initial).Contains) (sessionLabels initial.rip l j) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) (sequence_operand o.v bound) trivial) ?_
    refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial (sequence_operand o.v bound)) ?_
    refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) (scratch_operand o.v 24 (by decide)) trivial) ?_
    refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial (stamp_operand o.v bound)) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial (spill_zero o)) ?_
    refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial (local_access o 8 (by decide))) ?_
    refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  exact .nil

theorem miss_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (probeLabels initial.rip l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 53 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 54 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 55 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 13096 16 (by decide))) ?_
    refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 13096 0 (by decide))) ?_
    refine .cons (authorize o 57 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 13096 8 (by decide))) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 58 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 59 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 63 rfl (by exact of_decide_eq_true rfl) trivial (spill_zero o)) ?_
    refine .cons (authorize o 64 rfl (by exact of_decide_eq_true rfl) trivial (local_access o 8 (by decide))) ?_
    exact .nil
  exact .nil

theorem encoder_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (encodeLabels initial.rip l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 65 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 66 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 6776 16 (by decide))) ?_
    refine .cons (authorize o 67 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 6776 0 (by decide))) ?_
    refine .cons (authorize o 68 rfl (by exact of_decide_eq_true rfl) trivial (scratch_field o.v 6776 8 (by decide))) ?_
    refine .cons (authorize o 69 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 70 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 71 rfl (by exact of_decide_eq_true rfl) (spill_zero o) trivial) ?_
    refine .cons (authorize o 72 rfl (by exact of_decide_eq_true rfl) (local_access o 8 (by decide)) trivial) ?_
    refine .cons (authorize o 73 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 74 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 75 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  exact .nil

theorem queue_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) (sendLabels initial.rip l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 76 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 77 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 78 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
    exact .nil
  refine .cons trivial ?_
  exact .nil

theorem exit_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode initial).Contains) ([.body (returnTrace initial)]) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 79 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 80 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 81 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
    refine .cons (authorize o 82 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
    refine .cons (authorize o 83 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
    refine .cons (authorize o 84 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
    refine .cons (authorize o 85 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
    refine .cons (authorize o 86 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
    refine .cons (authorize o 87 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
    exact .nil
  exact .nil

end Discv5.SendMessage.X86_64
