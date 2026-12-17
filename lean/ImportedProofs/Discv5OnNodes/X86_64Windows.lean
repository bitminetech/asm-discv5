import ImportedProofs.Discv5OnNodes.X86_64Addressing

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

open SendMessage (Every)

theorem checked_enter (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .enter) := by
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_idSize (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .idSize) := by
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) (size_access o) trivial) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_totalField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_fieldEvents initial.rip (top l)) := by
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_totalItem (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (item_uintEvents initial.rip (top l)) := by
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_totalTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .totalTest) := by
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_saveCount (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .saveCount) := by
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial (slot_access o (.inl rfl))) ?_
  exact .nil

theorem checked_recordsField (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_field_2Events initial.rip (top l)) := by
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_present (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .present) := by
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_kind (o : Start l i d code initial) (within : InRange l i (.body .kind)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .kind) := by
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) (descriptor_access o within 0 (by decide)) trivial) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_saveRoot (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .saveRoot) := by
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial (slot_access o (.inr rfl))) ?_
  exact .nil

theorem checked_loadId (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (load_beEvents initial.rip (top l)) := by
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_identify (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_matchEvents initial.rip (top l)) := by
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_matchTest (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .matchTest) := by
  refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_select (o : Start l i d code initial) (within : InRange l i (.body .select)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .select) := by
  refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) (request_access o within 126 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_activate (o : Start l i d code initial) (within : InRange l i (.body .activate)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .activate) := by
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) (request_access o within 127 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) (meta_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) (flag_access o) trivial) ?_
  refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_prepare (o : Start l i d code initial) (within : InRange l i (.body .prepare)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .prepare) := by
  refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) (header_access o) trivial) ?_
  refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) (slot_access o (.inr rfl)) trivial) ?_
  refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) (descriptor_access o within 24 (by decide)) trivial) ?_
  refine .cons (authorize o 53 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 54 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .inspect) := by
  refine .cons (authorize o 55 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i d code initial) (within : InRange l i (.body (.advance j))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.advance j)) := by
  refine .cons (authorize o 57 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 58 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 59 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) (span_access o within) trivial) ?_
  exact .nil

theorem checked_visit (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (nodes_recordEvents initial.rip (top l)) := by
  refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 63 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 64 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 65 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 66 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 67 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 68 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 69 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_again (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .again) := by
  refine .cons (authorize o 70 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_known (o : Start l i d code initial) (within : InRange l i (.body .known)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .known) := by
  refine .cons (authorize o 71 rfl (by exact of_decide_eq_true rfl) (request_access o within 138 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 72 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 73 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_setLimit (o : Start l i d code initial) (within : InRange l i (.body .setLimit)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .setLimit) := by
  refine .cons (authorize o 74 rfl (by exact of_decide_eq_true rfl) (slot_access o (.inl rfl)) trivial) ?_
  refine .cons (authorize o 75 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 76 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 77 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 78 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 79 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 80 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 81 rfl (by exact of_decide_eq_true rfl) trivial (request_access o within 138 1 (by decide) (by decide))) ?_
  exact .nil

theorem checked_increase (o : Start l i d code initial) (within : InRange l i (.body .increase)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .increase) := by
  refine .cons (authorize o 82 rfl (by exact of_decide_eq_true rfl) (request_access o within 137 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 83 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 84 rfl (by exact of_decide_eq_true rfl) trivial (request_access o within 137 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 85 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 86 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (request_endEvents initial.rip (top l)) := by
  refine .cons (authorize o 87 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 88 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 89 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 90 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_afterEnd (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .afterEnd) := by
  refine .cons (authorize o 91 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_extend (o : Start l i d code initial) (within : InRange l i (.body .extend)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .extend) := by
  refine .cons (authorize o 92 rfl (by exact of_decide_eq_true rfl) (meta_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 93 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 94 rfl (by exact of_decide_eq_true rfl) trivial (request_access o within 128 8 (by decide) (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .leave) := by
  refine .cons (authorize o 95 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 96 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 97 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 98 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 99 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 100 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 101 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 102 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.OnNodes.X86_64
