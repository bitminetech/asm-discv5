import ImportedProofs.Discv5RequestsResend.RISCV64Addressing
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open SendMessage (Every)

theorem checked_enter (o : Start p base l i a code initial) :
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

theorem checked_test (o : Start p base l i a code initial) (j : Fin 32) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l (.test j)) := by
  refine .cons (authorize o 22 rfl (slot_access o j.isLt 124 1 (by decide)) trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .advance) := by
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  exact .nil

theorem checked_self (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .self) := by
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

theorem checked_nodeResult (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .nodeResult) := by
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  exact .nil

theorem checked_endpointResult (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .endpointResult) := by
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  exact .nil

theorem checked_refresh (o : Start p base l i a code initial) (j : Fin 32) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l (.refresh j)) := by
  refine .cons (authorize o 46 rfl (work_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  refine .cons (authorize o 48 rfl trivial (slot_access o j.isLt 128 8 (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l .leave) := by
  refine .cons (authorize o 52 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 53 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 54 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 55 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 56 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 57 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 58 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 59 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 60 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 61 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 62 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 63 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 64 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 65 rfl trivial trivial) ?_
  refine .cons (authorize o 66 rfl trivial trivial) ?_
  exact .nil

theorem checked_node (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (nodeEvents base) := by
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  exact .nil

theorem checked_endpoint (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (endpointEvents base) := by
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  exact .nil

theorem checked_message (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (messageEvents base) := by
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  exact .nil

theorem checked_send (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (sendEvents base) := by
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  exact .nil

theorem checked_nonce (o : Start p base l i a code initial) :
    Every (Authorized l (callerCode base).Contains) (nonceEvents base) := by
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  exact .nil


end Discv5.RequestsResend.RISCV64
