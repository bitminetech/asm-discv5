import ImportedProofs.Discv5SendMessage.RISCV64Guarded

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

variable {initial : Machine} {c : Context p l i code}

theorem front_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode c.base).Contains) (frontLabels c.base l initial) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 0 (by rw [show sitePC c.base 0 = c.base from BitVec.add_zero _]; rfl) trivial trivial) ?_
    refine .cons (authorize o 1 rfl trivial (stack_access o 112 0 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 2 rfl trivial (stack_access o 112 8 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 3 rfl trivial (stack_access o 112 16 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 4 rfl trivial (stack_access o 112 24 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 5 rfl trivial (stack_access o 112 32 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 6 rfl trivial (stack_access o 112 40 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 7 rfl trivial (stack_access o 112 48 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 8 rfl trivial (stack_access o 112 56 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 9 rfl trivial (stack_access o 112 64 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 10 rfl trivial (stack_access o 112 72 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 11 rfl trivial (stack_access o 112 80 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 12 rfl trivial (stack_access o 112 88 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 13 rfl trivial (stack_access o 112 96 8 (by decide) (by decide) (by decide))) ?_
    refine .cons (authorize o 14 rfl trivial trivial) ?_
    refine .cons (authorize o 15 rfl trivial trivial) ?_
    refine .cons (authorize o 16 rfl trivial trivial) ?_
    refine .cons (authorize o 17 rfl (scratch_operand o.v 8 (by decide)) trivial) ?_
    refine .cons (authorize o 18 rfl trivial trivial) ?_
    refine .cons (authorize o 19 rfl trivial (scratch_field o.v 1200 32 (by decide))) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 20 rfl trivial trivial) ?_
    refine .cons (authorize o 21 rfl trivial trivial) ?_
    refine .cons (authorize o 22 rfl trivial trivial) ?_
    refine .cons (authorize o 23 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 24 rfl trivial trivial) ?_
    refine .cons (authorize o 25 rfl trivial trivial) ?_
    refine .cons (authorize o 26 rfl trivial trivial) ?_
    refine .cons (authorize o 27 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 28 rfl trivial trivial) ?_
    refine .cons (authorize o 29 rfl trivial trivial) ?_
    refine .cons (authorize o 30 rfl trivial trivial) ?_
    refine .cons (authorize o 31 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 32 rfl trivial trivial) ?_
    refine .cons (authorize o 33 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem hit_inspected (o : Origin c initial) (bound : j < 256) :
    Every (Inspected l (callerCode c.base).Contains) (sessionLabels c.base l j) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 34 rfl (sequence_operand o.v bound) trivial) ?_
    refine .cons (authorize o 35 rfl trivial trivial) ?_
    refine .cons (authorize o 36 rfl trivial (sequence_operand o.v bound)) ?_
    refine .cons (authorize o 37 rfl (scratch_operand o.v 24 (by decide)) trivial) ?_
    refine .cons (authorize o 38 rfl trivial trivial) ?_
    refine .cons (authorize o 39 rfl trivial (stamp_operand o.v bound)) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 40 rfl trivial trivial) ?_
    refine .cons (authorize o 41 rfl trivial trivial) ?_
    refine .cons (authorize o 42 rfl trivial trivial) ?_
    refine .cons (authorize o 43 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 44 rfl trivial trivial) ?_
    refine .cons (authorize o 45 rfl trivial trivial) ?_
    refine .cons (authorize o 46 rfl trivial trivial) ?_
    refine .cons (authorize o 47 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 48 rfl trivial trivial) ?_
    refine .cons (authorize o 49 rfl trivial trivial) ?_
    refine .cons (authorize o 50 rfl trivial trivial) ?_
    refine .cons (authorize o 51 rfl trivial trivial) ?_
    refine .cons (authorize o 52 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem miss_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode c.base).Contains) (probeLabels c.base l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 53 rfl trivial trivial) ?_
    refine .cons (authorize o 54 rfl trivial trivial) ?_
    refine .cons (authorize o 55 rfl trivial trivial) ?_
    refine .cons (authorize o 56 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 57 rfl trivial trivial) ?_
    refine .cons (authorize o 58 rfl trivial trivial) ?_
    refine .cons (authorize o 59 rfl trivial trivial) ?_
    refine .cons (authorize o 60 rfl trivial trivial) ?_
    refine .cons (authorize o 61 rfl trivial trivial) ?_
    refine .cons (authorize o 62 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 63 rfl trivial trivial) ?_
    refine .cons (authorize o 64 rfl trivial trivial) ?_
    refine .cons (authorize o 65 rfl trivial trivial) ?_
    refine .cons (authorize o 66 rfl trivial trivial) ?_
    refine .cons (authorize o 67 rfl trivial (scratch_field o.v 13096 16 (by decide))) ?_
    refine .cons (authorize o 68 rfl trivial trivial) ?_
    refine .cons (authorize o 69 rfl trivial (scratch_field o.v 13096 0 (by decide))) ?_
    refine .cons (authorize o 70 rfl trivial trivial) ?_
    refine .cons (authorize o 71 rfl trivial (scratch_field o.v 13096 8 (by decide))) ?_
    exact .nil
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 72 rfl trivial trivial) ?_
    refine .cons (authorize o 73 rfl trivial trivial) ?_
    refine .cons (authorize o 74 rfl trivial trivial) ?_
    refine .cons (authorize o 75 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 76 rfl trivial trivial) ?_
    refine .cons (authorize o 77 rfl trivial trivial) ?_
    refine .cons (authorize o 78 rfl trivial trivial) ?_
    refine .cons (authorize o 79 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem encoder_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode c.base).Contains) (encodeLabels c.base l) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 80 rfl trivial trivial) ?_
    refine .cons (authorize o 81 rfl trivial trivial) ?_
    refine .cons (authorize o 82 rfl trivial trivial) ?_
    refine .cons (authorize o 83 rfl trivial (scratch_field o.v 6776 16 (by decide))) ?_
    refine .cons (authorize o 84 rfl trivial trivial) ?_
    refine .cons (authorize o 85 rfl trivial (scratch_field o.v 6776 0 (by decide))) ?_
    refine .cons (authorize o 86 rfl trivial trivial) ?_
    refine .cons (authorize o 87 rfl trivial (scratch_field o.v 6776 8 (by decide))) ?_
    refine .cons (authorize o 88 rfl trivial trivial) ?_
    refine .cons (authorize o 89 rfl trivial trivial) ?_
    refine .cons (authorize o 90 rfl trivial trivial) ?_
    refine .cons (authorize o 91 rfl trivial trivial) ?_
    refine .cons (authorize o 92 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 93 rfl trivial trivial) ?_
    exact .nil
  exact .nil

theorem queue_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode c.base).Contains) (sendLabels c.base) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 94 rfl trivial trivial) ?_
    refine .cons (authorize o 95 rfl trivial trivial) ?_
    refine .cons (authorize o 96 rfl trivial trivial) ?_
    exact .nil
  refine .cons trivial ?_
  exact .nil

theorem exit_inspected (o : Origin c initial) :
    Every (Inspected l (callerCode c.base).Contains) ([.body (returnTrace initial c.base)]) := by
  refine .cons ?_ ?_
  ·
    refine .cons (authorize o 97 rfl trivial trivial) ?_
    refine .cons (authorize o 98 rfl (stack_access o 112 0 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 99 rfl (stack_access o 112 8 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 100 rfl (stack_access o 112 16 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 101 rfl (stack_access o 112 24 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 102 rfl (stack_access o 112 32 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 103 rfl (stack_access o 112 40 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 104 rfl (stack_access o 112 48 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 105 rfl (stack_access o 112 56 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 106 rfl (stack_access o 112 64 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 107 rfl (stack_access o 112 72 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 108 rfl (stack_access o 112 80 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 109 rfl (stack_access o 112 88 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 110 rfl (stack_access o 112 96 8 (by decide) (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 111 rfl trivial trivial) ?_
    refine .cons (authorize o 112 rfl trivial trivial) ?_
    exact .nil
  exact .nil

end Discv5.SendMessage.RISCV64
