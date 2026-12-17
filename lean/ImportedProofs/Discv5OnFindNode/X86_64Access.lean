import ImportedProofs.Discv5OnFindNode.X86_64Addressing
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

open SendMessage (Every)

theorem zero_access (h : Operand l (some (q,8))) :
    Operand l (some (q+0#64,8)) := by rwa [BitVec.add_zero]

theorem stash_access (o : Start l i d code initial) : Operand l (some (top l,8)) := by
  have h := frame_access o 0 8 (by decide)
  change Operand l (some ((stack initial).base+0#64,8)) at h
  rwa [BitVec.add_zero,o.sp] at h

theorem checked_enter (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .enter) := by
  refine .cons (authorize o 0 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 8 (by decide))) ?_
  refine .cons (authorize o 1 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 16 (by decide))) ?_
  refine .cons (authorize o 2 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 24 (by decide))) ?_
  refine .cons (authorize o 3 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 32 (by decide))) ?_
  refine .cons (authorize o 4 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 40 (by decide))) ?_
  refine .cons (authorize o 5 rfl (by exact of_decide_eq_true rfl) trivial (spill_access o 48 (by decide))) ?_
  refine .cons (authorize o 6 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_field (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (msg_fieldEvents initial.rip (top l)) := by
  refine .cons (authorize o 7 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 8 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 9 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_present (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .present) := by
  refine .cons (authorize o 10 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 11 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_kind (o : Start l i d code initial) (within : InRange l i (.body .kind)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .kind) := by
  refine .cons (authorize o 12 rfl (by exact of_decide_eq_true rfl) (zero_access (kind_access o within)) trivial) ?_
  refine .cons (authorize o 13 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_parse (o : Start l i d code initial) (within : InRange l i (.body .parse)) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .parse) := by
  refine .cons (authorize o 14 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 15 rfl (by exact of_decide_eq_true rfl) (header_access o) trivial) ?_
  refine .cons (authorize o 16 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 17 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 18 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 19 rfl (by exact of_decide_eq_true rfl) (list_access o within) trivial) ?_
  refine .cons (authorize o 20 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 21 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 22 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .inspect) := by
  refine .cons (authorize o 23 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 24 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_item (o : Start l i d code initial) (within : j < (shape i.query).records) :
    Every (Authorized l (callerCode initial).Contains) (itemAddressTrace initial.rip (location l i.query j+24#64) ++ item_uintEvents initial.rip (top l)) := by
  refine .cons (authorize o 25 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 26 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 27 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 28 rfl (by exact of_decide_eq_true rfl) (span_access o within) trivial) ?_
  refine .cons (authorize o 29 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 30 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_decode (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .decode) := by
  refine .cons (authorize o 31 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 32 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_range (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .range) := by
  refine .cons (authorize o 33 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 34 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_capacity (o : Start l i d code initial) (n : Nat) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.capacity n)) := by
  simp only [localTrace]
  split
  · refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 35 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 36 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    refine .cons (authorize o 37 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
    exact .nil

theorem checked_probe (o : Start l i d code initial) (n : Nat) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.probe n)) := by
  refine .cons (authorize o 38 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 39 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_compare (o : Start l i d code initial) (within : InRange l i (.body (.compare n))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.compare n)) := by
  refine .cons (authorize o 40 rfl (by exact of_decide_eq_true rfl) (scratch_access ((distance_in o.before.valid within).trans (temporary_in o.before.valid))) trivial) ?_
  refine .cons (authorize o 41 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .advance) := by
  refine .cons (authorize o 42 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 43 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_insert (o : Start l i d code initial) (within : InRange l i (.body (.insert n))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.insert n)) := by
  refine .cons (authorize o 44 rfl (by exact of_decide_eq_true rfl) trivial (scratch_access ((distance_in o.before.valid within).trans (temporary_in o.before.valid)))) ?_
  refine .cons (authorize o 45 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 46 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_beginSelect (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .beginSelect) := by
  refine .cons (authorize o 47 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 48 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_results (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .results) := by
  refine .cons (authorize o 49 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 50 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_room (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .room) := by
  refine .cons (authorize o 51 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 52 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_next (o : Start l i d code initial) (within : InRange l i (.body (.next n))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.next n)) := by
  refine .cons (authorize o 53 rfl (by exact of_decide_eq_true rfl) (scratch_access ((distance_in o.before.valid within).trans (temporary_in o.before.valid))) trivial) ?_
  refine .cons (authorize o 54 rfl (by exact of_decide_eq_true rfl) trivial (stash_access o)) ?_
  refine .cons (authorize o 55 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 56 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 57 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_self (o : Start l i d code initial) (within : InRange l i (.body (.self n))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.self n)) := by
  refine .cons (authorize o 58 rfl (by exact of_decide_eq_true rfl) trivial (scratch_access ((selector_in o.before.valid within).trans (temporary_in o.before.valid)))) ?_
  refine .cons (authorize o 59 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 60 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_remote (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .remote) := by
  refine .cons (authorize o 61 rfl (by exact of_decide_eq_true rfl) (work_access o) trivial) ?_
  refine .cons (authorize o 62 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 63 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_slotRoom (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .slotRoom) := by
  refine .cons (authorize o 64 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 65 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_marker (o : Start l i d code initial) (within : InRange l i (.body (.marker j))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.marker j)) := by
  refine .cons (authorize o 66 rfl (by exact of_decide_eq_true rfl) (peer_access o within 104 (by decide)) trivial) ?_
  refine .cons (authorize o 67 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_live (o : Start l i d code initial) (within : InRange l i (.body (.live j))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.live j)) := by
  refine .cons (authorize o 68 rfl (by exact of_decide_eq_true rfl) (peer_access o within 106 (by decide)) trivial) ?_
  refine .cons (authorize o 69 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_distance (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localIdentityTrace initial.rip (l.scratch.base+8#64) ++ log_distanceEvents initial.rip (top l)) := by
  refine .cons (authorize o 70 rfl (by exact of_decide_eq_true rfl) (work_access o) trivial) ?_
  refine .cons (authorize o 71 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 72 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 73 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_matchId (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .matchId) := by
  refine .cons (authorize o 74 rfl (by exact of_decide_eq_true rfl) (stash_access o) trivial) ?_
  refine .cons (authorize o 75 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_put (o : Start l i d code initial) (within : InRange l i (.body (.put n))) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i (.put n)) := by
  refine .cons (authorize o 76 rfl (by exact of_decide_eq_true rfl) trivial (scratch_access ((selector_in o.before.valid within).trans (temporary_in o.before.valid)))) ?_
  refine .cons (authorize o 77 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_step (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .step) := by
  refine .cons (authorize o 78 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 79 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 80 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_done (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .done) := by
  refine .cons (authorize o 81 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  exact .nil

theorem checked_measure (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (nodes_packEvents initial.rip (top l)) := by
  refine .cons (authorize o 82 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 83 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 84 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 85 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 86 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_send (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (nodes_pack_4Events initial.rip (top l)) := by
  refine .cons (authorize o 87 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 88 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 89 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 90 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 91 rfl (by exact of_decide_eq_true rfl) trivial (call_access o)) ?_
  exact .nil

theorem checked_leave (o : Start l i d code initial) :
    Every (Authorized l (callerCode initial).Contains) (localTrace initial l i .leave) := by
  refine .cons (authorize o 92 rfl (by exact of_decide_eq_true rfl) trivial trivial) ?_
  refine .cons (authorize o 93 rfl (by exact of_decide_eq_true rfl) (spill_access o 48 (by decide)) trivial) ?_
  refine .cons (authorize o 94 rfl (by exact of_decide_eq_true rfl) (spill_access o 40 (by decide)) trivial) ?_
  refine .cons (authorize o 95 rfl (by exact of_decide_eq_true rfl) (spill_access o 32 (by decide)) trivial) ?_
  refine .cons (authorize o 96 rfl (by exact of_decide_eq_true rfl) (spill_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 97 rfl (by exact of_decide_eq_true rfl) (spill_access o 16 (by decide)) trivial) ?_
  refine .cons (authorize o 98 rfl (by exact of_decide_eq_true rfl) (spill_access o 8 (by decide)) trivial) ?_
  refine .cons (authorize o 99 rfl (by exact of_decide_eq_true rfl) (link_read o) trivial) ?_
  exact .nil

end Discv5.OnFindNode.X86_64
