import ImportedProofs.Discv5OnNodes.ARM64Addressing

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .enter) := by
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
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .idSize) := by
  refine .cons (authorize o 8 rfl (size_access o) trivial) ?_
  refine .cons (authorize o 9 rfl trivial trivial) ?_
  refine .cons (authorize o 10 rfl trivial trivial) ?_
  exact .nil

theorem checked_totalField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_fieldEvents initial.pc) := by
  refine .cons (authorize o 11 rfl trivial trivial) ?_
  refine .cons (authorize o 12 rfl trivial trivial) ?_
  exact .nil

theorem checked_totalItem (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (item_uintEvents initial.pc) := by
  refine .cons (authorize o 13 rfl trivial trivial) ?_
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  exact .nil

theorem checked_totalTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .totalTest) := by
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveCount (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .saveCount) := by
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  exact .nil

theorem checked_recordsField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_field_2Events initial.pc) := by
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  exact .nil

theorem checked_present (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .present) := by
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

theorem checked_kind (o : Start l i d code initial) (within : InRange l i (.body .kind)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .kind) := by
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl (kind_access o within) trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveRoot (_o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .saveRoot) := by
  exact .nil

theorem checked_loadId (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (load_beEvents initial.pc) := by
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  exact .nil

theorem checked_identify (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_matchEvents initial.pc) := by
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  exact .nil

theorem checked_matchTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .matchTest) := by
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  exact .nil

theorem checked_select (o : Start l i d code initial) (within : InRange l i (.body .select)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .select) := by
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl (request_access o within 126 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  exact .nil

theorem checked_activate (o : Start l i d code initial) (within : InRange l i (.body .activate)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .activate) := by
  refine .cons (authorize o 40 rfl (request_access o within 127 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl (meta_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl trivial trivial) ?_
  refine .cons (authorize o 48 rfl trivial trivial) ?_
  refine .cons (authorize o 49 rfl trivial trivial) ?_
  refine .cons (authorize o 50 rfl (flag_access o) trivial) ?_
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  exact .nil

theorem checked_prepare (o : Start l i d code initial) (within : InRange l i (.body .prepare)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .prepare) := by
  refine .cons (authorize o 53 rfl trivial trivial) ?_
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  refine .cons (authorize o 55 rfl (header_access o) trivial) ?_
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl (descriptor_access o within 24 (by decide)) trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .inspect) := by
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i d code initial) (within : InRange l i (.body (.advance j))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.advance j)) := by
  refine .cons (authorize o 64 rfl trivial trivial) ?_
  refine .cons (authorize o 65 rfl (span_access o within) trivial) ?_
  refine .cons (authorize o 66 rfl trivial trivial) ?_
  exact .nil

theorem checked_visit (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (nodes_recordEvents initial.pc) := by
  refine .cons (authorize o 67 rfl trivial trivial) ?_
  refine .cons (authorize o 68 rfl trivial trivial) ?_
  refine .cons (authorize o 69 rfl trivial trivial) ?_
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  refine .cons (authorize o 71 rfl trivial trivial) ?_
  refine .cons (authorize o 72 rfl trivial trivial) ?_
  refine .cons (authorize o 73 rfl trivial trivial) ?_
  refine .cons (authorize o 74 rfl trivial trivial) ?_
  refine .cons (authorize o 75 rfl trivial trivial) ?_
  refine .cons (authorize o 76 rfl trivial trivial) ?_
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  refine .cons (authorize o 78 rfl trivial trivial) ?_
  refine .cons (authorize o 79 rfl trivial trivial) ?_
  refine .cons (authorize o 80 rfl trivial trivial) ?_
  refine .cons (authorize o 81 rfl trivial trivial) ?_
  refine .cons (authorize o 82 rfl trivial trivial) ?_
  refine .cons (authorize o 83 rfl trivial trivial) ?_
  refine .cons (authorize o 84 rfl trivial trivial) ?_
  refine .cons (authorize o 85 rfl trivial trivial) ?_
  refine .cons (authorize o 86 rfl trivial trivial) ?_
  refine .cons (authorize o 87 rfl trivial trivial) ?_
  exact .nil

theorem checked_again (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .again) := by
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  exact .nil

theorem checked_known (o : Start l i d code initial) (within : InRange l i (.body .known)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .known) := by
  refine .cons (authorize o 89 rfl (request_access o within 138 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 90 rfl trivial trivial) ?_
  exact .nil

theorem checked_setLimit (o : Start l i d code initial) (within : InRange l i (.body .setLimit)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .setLimit) := by
  refine .cons (authorize o 91 rfl trivial trivial) ?_
  refine .cons (authorize o 92 rfl trivial trivial) ?_
  refine .cons (authorize o 93 rfl trivial trivial) ?_
  refine .cons (authorize o 94 rfl trivial trivial) ?_
  refine .cons (authorize o 95 rfl trivial trivial) ?_
  refine .cons (authorize o 96 rfl trivial trivial) ?_
  refine .cons (authorize o 97 rfl trivial (request_access o within 138 1 (by decide) (by decide))) ?_
  exact .nil

theorem checked_increase (o : Start l i d code initial) (within : InRange l i (.body .increase)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .increase) := by
  refine .cons (authorize o 98 rfl (request_access o within 137 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 99 rfl trivial trivial) ?_
  refine .cons (authorize o 100 rfl trivial (request_access o within 137 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 101 rfl trivial trivial) ?_
  refine .cons (authorize o 102 rfl trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_endEvents initial.pc) := by
  refine .cons (authorize o 103 rfl trivial trivial) ?_
  refine .cons (authorize o 104 rfl trivial trivial) ?_
  refine .cons (authorize o 105 rfl trivial trivial) ?_
  refine .cons (authorize o 106 rfl trivial trivial) ?_
  exact .nil

theorem checked_afterEnd (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .afterEnd) := by
  refine .cons (authorize o 107 rfl trivial trivial) ?_
  exact .nil

theorem checked_extend (o : Start l i d code initial) (within : InRange l i (.body .extend)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .extend) := by
  refine .cons (authorize o 108 rfl (meta_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 109 rfl trivial trivial) ?_
  refine .cons (authorize o 110 rfl trivial (request_access o within 128 8 (by decide) (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .leave) := by
  refine .cons (authorize o 111 rfl (frame_access o 80 16 (by decide)) trivial) ?_
  refine .cons (authorize o 112 rfl (frame_access o 64 16 (by decide)) trivial) ?_
  refine .cons (authorize o 113 rfl (frame_access o 48 16 (by decide)) trivial) ?_
  refine .cons (authorize o 114 rfl (frame_access o 32 16 (by decide)) trivial) ?_
  refine .cons (authorize o 115 rfl (frame_access o 16 16 (by decide)) trivial) ?_
  refine .cons (authorize o 116 rfl (frame_zero o) trivial) ?_
  refine .cons (authorize o 117 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnNodes.ARM64
