import ImportedProofs.Discv5LookupStart.RISCV64Addressing
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open SendMessage (Every)

theorem checked_enter (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .enter) := by
  refine .cons (authorize o 0 (by rw [show sitePC base 0 = base from BitVec.add_zero _]; rfl) trivial trivial) ?_
  refine .cons (authorize o 1 rfl trivial (frame_access o 0 8 (by decide))) ?_
  refine .cons (authorize o 2 rfl trivial (frame_access o 8 8 (by decide))) ?_
  refine .cons (authorize o 3 rfl trivial (frame_access o 16 8 (by decide))) ?_
  refine .cons (authorize o 4 rfl trivial (frame_access o 24 8 (by decide))) ?_
  refine .cons (authorize o 5 rfl trivial (frame_access o 32 8 (by decide))) ?_
  refine .cons (authorize o 6 rfl trivial (frame_access o 40 8 (by decide))) ?_
  refine .cons (authorize o 7 rfl trivial (frame_access o 48 8 (by decide))) ?_
  refine .cons (authorize o 8 rfl trivial (frame_access o 56 8 (by decide))) ?_
  refine .cons (authorize o 9 rfl trivial (frame_access o 64 8 (by decide))) ?_
  refine .cons (authorize o 10 rfl trivial (frame_access o 72 8 (by decide))) ?_
  refine .cons (authorize o 11 rfl trivial (frame_access o 80 8 (by decide))) ?_
  refine .cons (authorize o 12 rfl trivial (frame_access o 88 8 (by decide))) ?_
  refine .cons (authorize o 13 rfl trivial (frame_access o 96 8 (by decide))) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start p base l i book d code initial) (k : Fin 4) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l (.inspect k.val)) := by
  refine .cons (authorize o 21 rfl (lookup_access o k) trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .advance) := by
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  exact .nil

theorem checked_done (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (emit_doneEvents base) := by
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  exact .nil

theorem checked_full (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .full) := by
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  exact .nil

theorem checked_clear (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (zeroEvents base) := by
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  exact .nil

theorem checked_copy (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (copyEvents base) := by
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  exact .nil

theorem checked_activate (o : Start p base l i book d code initial) (k : Fin 4) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l (.activate k)) := by
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial (lookup_access o k)) ?_
  refine .cons (authorize o 40 rfl (work_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  exact .nil

theorem checked_member (o : Start p base l i book d code initial) (bound : n < NodeFind.slotCount) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l (.member n)) := by
  refine .cons (authorize o 45 rfl (marker_access o bound) trivial) ?_
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  exact .nil

theorem checked_insert (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (candidate_insertEvents base) := by
  refine .cons (authorize o 48 rfl trivial trivial) ?_
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  exact .nil

theorem checked_step (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .step) := by
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  refine .cons (authorize o 53 rfl trivial trivial) ?_
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  exact .nil

theorem checked_launch (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (lookup_advanceEvents base) := by
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start p base l i book d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .leave) := by
  refine .cons (authorize o 58 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 59 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 60 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 61 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 62 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 63 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 64 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 65 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 66 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 67 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 68 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 69 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 70 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 71 rfl trivial trivial) ?_
  refine .cons (authorize o 72 rfl trivial trivial) ?_
  exact .nil

end Discv5.LookupStart.RISCV64
