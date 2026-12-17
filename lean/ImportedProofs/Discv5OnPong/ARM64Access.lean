import ImportedProofs.Discv5OnPong.ARM64Addressing
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .enter) := by
  refine .cons (authorize o 0 (BitVec.add_zero _).symm trivial (frame_zero o)) ?_
  refine .cons (authorize o 1 rfl trivial trivial) ?_
  refine .cons (authorize o 2 rfl trivial (frame_access o 16 16 (by decide))) ?_
  refine .cons (authorize o 3 rfl trivial (frame_access o 32 16 (by decide))) ?_
  refine .cons (authorize o 4 rfl trivial (frame_access o 48 16 (by decide))) ?_
  refine .cons (authorize o 5 rfl trivial (frame_access o 64 16 (by decide))) ?_
  refine .cons (authorize o 6 rfl trivial (frame_access o 80 16 (by decide))) ?_
  refine .cons (authorize o 7 rfl trivial trivial) ?_
  exact .nil

theorem checked_idSize (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .idSize) := by
  refine .cons (authorize o 8 rfl (size_access o) trivial) ?_
  refine .cons (authorize o 9 rfl trivial trivial) ?_
  refine .cons (authorize o 10 rfl trivial trivial) ?_
  exact .nil

theorem checked_seqField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_fieldEvents initial.pc) := by
  refine .cons (authorize o 11 rfl trivial trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  exact .nil

theorem checked_seqItem (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (item_uintEvents initial.pc) := by
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  exact .nil

theorem checked_seqTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .seqTest) := by
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveSeq (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .saveSeq) := by
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  exact .nil

theorem checked_loadId (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (load_beEvents initial.pc) := by
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  exact .nil

theorem checked_identify (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_matchEvents initial.pc) := by
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  exact .nil

theorem checked_matchTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .matchTest) := by
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveRequest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .saveRequest) := by
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  exact .nil

theorem checked_ipField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_field_4Events initial.pc) := by
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  exact .nil

theorem checked_ipTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .ipTest) := by
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  exact .nil

theorem checked_ipKind (o : Start l i d code initial) (within : InRange l i d (.body .ipKind)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .ipKind) := by
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl (kind_access o within) trivial) ?_
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  exact .nil

theorem checked_four (o : Start l i d code initial) (within : InRange l i d (.body .four)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .four) := by
  refine .cons (authorize o 36 rfl (descriptor_access o within 16 (by decide)) trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  exact .nil

theorem checked_sixteen (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .sixteen) := by
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  exact .nil

theorem checked_portField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_field_5Events initial.pc) := by
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  exact .nil

theorem checked_portItem (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (item_uint_6Events initial.pc) := by
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  exact .nil

theorem checked_portTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .portTest) := by
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  exact .nil

theorem checked_portBound (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .portBound) := by
  refine .cons (authorize o 48 rfl trivial trivial) ?_
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  exact .nil

theorem checked_reserve (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (actionEvents initial.pc) := by
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  refine .cons (authorize o 53 rfl trivial trivial) ?_
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  exact .nil

theorem checked_room (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .room) := by
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  exact .nil

theorem checked_writePort (o : Start l i d code initial) (within : InRange l i d (.body .writePort)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .writePort) := by
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  refine .cons (authorize o 57 rfl trivial (output_access o within 16 (by decide))) ?_
  exact .nil

theorem checked_version (o : Start l i d code initial) (within : InRange l i d (.body .version)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .version) := by
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl trivial trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  refine .cons (authorize o 62 rfl trivial (output_access o within 24 (by decide))) ?_
  exact .nil

theorem checked_payload (o : Start l i d code initial) (within : InRange l i d (.body .payload)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .payload) := by
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  refine .cons (authorize o 64 rfl (descriptor_access o within 8 (by decide)) trivial) ?_
  refine .cons (authorize o 65 rfl trivial trivial) ?_
  refine .cons (authorize o 66 rfl trivial trivial) ?_
  refine .cons (authorize o 67 rfl trivial trivial) ?_
  exact .nil

theorem checked_copyIP (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (copyEvents initial.pc) := by
  refine .cons (authorize o 68 rfl trivial trivial) ?_
  refine .cons (authorize o 69 rfl trivial trivial) ?_
  exact .nil

theorem checked_copyId (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (copy_9Events initial.pc) := by
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  refine .cons (authorize o 71 rfl trivial trivial) ?_
  refine .cons (authorize o 72 rfl trivial trivial) ?_
  refine .cons (authorize o 73 rfl trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_endEvents initial.pc) := by
  refine .cons (authorize o 74 rfl trivial trivial) ?_
  refine .cons (authorize o 75 rfl trivial trivial) ?_
  refine .cons (authorize o 76 rfl trivial trivial) ?_
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  exact .nil

theorem checked_find (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (node_findEvents initial.pc) := by
  refine .cons (authorize o 78 rfl trivial trivial) ?_
  refine .cons (authorize o 79 rfl trivial trivial) ?_
  refine .cons (authorize o 80 rfl trivial trivial) ?_
  exact .nil

theorem checked_findTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .findTest) := by
  refine .cons (authorize o 81 rfl trivial trivial) ?_
  exact .nil

theorem checked_compare (o : Start l i d code initial) (within : InRange l i d (.body .compare)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .compare) := by
  refine .cons (authorize o 82 rfl trivial trivial) ?_
  refine .cons (authorize o 83 rfl (peer_access o within) trivial) ?_
  refine .cons (authorize o 84 rfl trivial trivial) ?_
  refine .cons (authorize o 85 rfl trivial trivial) ?_
  exact .nil

theorem checked_request (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_startEvents initial.pc) := by
  refine .cons (authorize o 86 rfl trivial trivial) ?_
  refine .cons (authorize o 87 rfl trivial trivial) ?_
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  refine .cons (authorize o 89 rfl trivial trivial) ?_
  refine .cons (authorize o 90 rfl trivial trivial) ?_
  refine .cons (authorize o 91 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i d .leave) := by
  refine .cons (authorize o 92 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 93 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 94 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 95 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 96 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 97 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 98 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnPong.ARM64
