import ImportedProofs.Discv5OnPong.RISCV64Addressing
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

open SendMessage (Every)

theorem checked_enter (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .enter) := by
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
  exact .nil

theorem checked_idSize (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .idSize) := by
  refine .cons (authorize o 15 rfl (size_access o) trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  exact .nil

theorem checked_seqField (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (msg_fieldEvents base) := by
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  exact .nil

theorem checked_seqItem (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (item_uintEvents base) := by
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  exact .nil

theorem checked_seqTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .seqTest) := by
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveSeq (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .saveSeq) := by
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  exact .nil

theorem checked_loadId (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (load_beEvents base) := by
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  exact .nil

theorem checked_identify (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (request_matchEvents base) := by
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_matchTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .matchTest) := by
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveRequest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .saveRequest) := by
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  exact .nil

theorem checked_ipField (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (msg_field_4Events base) := by
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  exact .nil

theorem checked_ipTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .ipTest) := by
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  exact .nil

theorem checked_ipKind (o : Start p base l i d code initial) (within : InRange l i d (.body .ipKind)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .ipKind) := by
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl (descriptor_access o within 0 (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  exact .nil

theorem checked_four (o : Start p base l i d code initial) (within : InRange l i d (.body .four)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .four) := by
  refine .cons (authorize o 43 rfl (descriptor_access o within 16 (by decide)) trivial) ?_
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  exact .nil

theorem checked_sixteen (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .sixteen) := by
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  exact .nil

theorem checked_portField (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (msg_field_5Events base) := by
  refine .cons (authorize o 48 rfl trivial trivial) ?_
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  exact .nil

theorem checked_portItem (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (item_uint_6Events base) := by
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  refine .cons (authorize o 53 rfl trivial trivial) ?_
  exact .nil

theorem checked_portTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .portTest) := by
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  exact .nil

theorem checked_portBound (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .portBound) := by
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  exact .nil

theorem checked_reserve (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (actionEvents base) := by
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl trivial trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  exact .nil

theorem checked_room (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .room) := by
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  exact .nil

theorem checked_writePort (o : Start p base l i d code initial) (within : InRange l i d (.body .writePort)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .writePort) := by
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  refine .cons (authorize o 64 rfl trivial (output_access o within 16 (by decide))) ?_
  exact .nil

theorem checked_version (o : Start p base l i d code initial) (within : InRange l i d (.body .version)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .version) := by
  simp only [localTrace]
  split
  · refine .cons (authorize o 65 rfl trivial trivial) ?_
    refine .cons (authorize o 66 rfl trivial trivial) ?_
    refine .cons (authorize o 67 rfl trivial trivial) ?_
    refine .cons (authorize o 69 rfl trivial (output_access o within 24 (by decide))) ?_
    exact .nil
  · refine .cons (authorize o 65 rfl trivial trivial) ?_
    refine .cons (authorize o 66 rfl trivial trivial) ?_
    refine .cons (authorize o 67 rfl trivial trivial) ?_
    refine .cons (authorize o 68 rfl trivial trivial) ?_
    refine .cons (authorize o 69 rfl trivial (output_access o within 24 (by decide))) ?_
    exact .nil

theorem checked_payload (o : Start p base l i d code initial) (within : InRange l i d (.body .payload)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .payload) := by
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  refine .cons (authorize o 71 rfl (descriptor_access o within 8 (by decide)) trivial) ?_
  refine .cons (authorize o 72 rfl trivial trivial) ?_
  refine .cons (authorize o 73 rfl trivial trivial) ?_
  refine .cons (authorize o 74 rfl trivial trivial) ?_
  refine .cons (authorize o 75 rfl trivial trivial) ?_
  exact .nil

theorem checked_copyIP (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (copyEvents base) := by
  refine .cons (authorize o 76 rfl trivial trivial) ?_
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  exact .nil

theorem checked_copyId (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (copy_9Events base) := by
  refine .cons (authorize o 78 rfl trivial trivial) ?_
  refine .cons (authorize o 79 rfl trivial trivial) ?_
  refine .cons (authorize o 80 rfl trivial trivial) ?_
  refine .cons (authorize o 81 rfl trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (request_endEvents base) := by
  refine .cons (authorize o 82 rfl trivial trivial) ?_
  refine .cons (authorize o 83 rfl trivial trivial) ?_
  refine .cons (authorize o 84 rfl trivial trivial) ?_
  refine .cons (authorize o 85 rfl trivial trivial) ?_
  exact .nil

theorem checked_find (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (node_findEvents base) := by
  refine .cons (authorize o 86 rfl trivial trivial) ?_
  refine .cons (authorize o 87 rfl trivial trivial) ?_
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  exact .nil

theorem checked_findTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .findTest) := by
  refine .cons (authorize o 89 rfl trivial trivial) ?_
  exact .nil

theorem checked_compare (o : Start p base l i d code initial) (within : InRange l i d (.body .compare)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .compare) := by
  refine .cons (authorize o 90 rfl trivial trivial) ?_
  refine .cons (authorize o 91 rfl (peer_access o within) trivial) ?_
  refine .cons (authorize o 92 rfl trivial trivial) ?_
  exact .nil

theorem checked_request (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (request_startEvents base) := by
  refine .cons (authorize o 93 rfl trivial trivial) ?_
  refine .cons (authorize o 94 rfl trivial trivial) ?_
  refine .cons (authorize o 95 rfl trivial trivial) ?_
  refine .cons (authorize o 96 rfl trivial trivial) ?_
  refine .cons (authorize o 97 rfl trivial trivial) ?_
  refine .cons (authorize o 98 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i d .leave) := by
  refine .cons (authorize o 99 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 100 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 101 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 102 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 103 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 104 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 105 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 106 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 107 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 108 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 109 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 110 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 111 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 112 rfl trivial trivial) ?_
  refine .cons (authorize o 113 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnPong.RISCV64
