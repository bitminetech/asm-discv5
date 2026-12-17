import ImportedProofs.Discv5OnFindNode.RISCV64Addressing
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

open SendMessage (Every)

theorem zero_access (h : Operand l (some (q,8))) :
    Operand l (some (q+0#64,8)) := by rwa [BitVec.add_zero]

theorem item_span (o : Start p base l i d code initial) (fit : j < (shape i.query).records) :
    Operand l (some (((num j <<< 5) + origin l i.query)+24#64,8)) := by
  rw [BitVec.add_comm (num j <<< 5),← location_eq]
  exact span_access o fit

theorem prior_access (o : Start p base l i d code initial) (fit : n < 16) :
    Operand l (some (((num n <<< 3) + (l.scratch.base+13280#64))+0#64,8)) := by
  have loc : ((num n <<< 3) + (l.scratch.base+13280#64))+0#64 = distances l n := by
    rw [BitVec.add_zero,BitVec.add_comm]
    rfl
  rw [loc]
  exact (scratch_access ((distance_in o.before.valid fit).trans (temporary_in o.before.valid)))

theorem checked_enter (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .enter) := by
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
  exact .nil

theorem checked_field (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (msg_fieldEvents base) := by
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  refine .cons (authorize o 15 rfl trivial trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  exact .nil

theorem checked_present (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .present) := by
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  exact .nil

theorem checked_kind (o : Start p base l i d code initial) (within : InRange l i (.body .kind)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .kind) := by
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl (zero_access (kind_access o within)) trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

theorem checked_parse (o : Start p base l i d code initial) (within : InRange l i (.body .parse)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .parse) := by
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl (header_access o) trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  refine .cons (authorize o 29 rfl (list_access o within) trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .inspect) := by
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  exact .nil

theorem checked_item (o : Start p base l i d code initial) (within : j < (shape i.query).records) :
    Every (Authorized l (callerCode base).Contains) (itemAddressTrace base (num j) (origin l i.query) ++ item_uintEvents base) := by
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl (item_span o within) trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  exact .nil

theorem checked_decode (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .decode) := by
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  exact .nil

theorem checked_range (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .range) := by
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  exact .nil

theorem checked_capacity (o : Start p base l i d code initial) (n : Nat) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.capacity n)) := by
  simp only [localTrace]
  split
  · refine .cons (authorize o 44 rfl trivial trivial) ?_
    refine .cons (authorize o 45 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 44 rfl trivial trivial) ?_
    refine .cons (authorize o 45 rfl trivial trivial) ?_
    refine .cons (authorize o 46 rfl trivial trivial) ?_
    refine .cons (authorize o 47 rfl trivial trivial) ?_
    refine .cons (authorize o 48 rfl trivial trivial) ?_
    refine .cons (authorize o 49 rfl trivial trivial) ?_
    exact .nil

theorem checked_probe (o : Start p base l i d code initial) (n : Nat) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.probe n)) := by
  refine .cons (authorize o 50 rfl trivial trivial) ?_
  exact .nil

theorem checked_compare (o : Start p base l i d code initial) (within : InRange l i (.body (.compare n))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.compare n)) := by
  refine .cons (authorize o 51 rfl trivial trivial) ?_
  refine .cons (authorize o 52 rfl trivial trivial) ?_
  refine .cons (authorize o 53 rfl (prior_access o within) trivial) ?_
  refine .cons (authorize o 54 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .advance) := by
  refine .cons (authorize o 55 rfl trivial trivial) ?_
  refine .cons (authorize o 56 rfl trivial trivial) ?_
  exact .nil

theorem checked_insert (o : Start p base l i d code initial) (within : InRange l i (.body (.insert n))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.insert n)) := by
  refine .cons (authorize o 57 rfl trivial trivial) ?_
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl trivial (zero_access (scratch_access ((distance_in o.before.valid within).trans (temporary_in o.before.valid))))) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  exact .nil

theorem checked_beginSelect (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .beginSelect) := by
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  exact .nil

theorem checked_results (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .results) := by
  refine .cons (authorize o 64 rfl trivial trivial) ?_
  exact .nil

theorem checked_room (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .room) := by
  refine .cons (authorize o 65 rfl trivial trivial) ?_
  refine .cons (authorize o 66 rfl trivial trivial) ?_
  exact .nil

theorem checked_next (o : Start p base l i d code initial) (within : InRange l i (.body (.next n))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.next n)) := by
  refine .cons (authorize o 67 rfl trivial trivial) ?_
  refine .cons (authorize o 68 rfl trivial trivial) ?_
  refine .cons (authorize o 69 rfl trivial trivial) ?_
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  refine .cons (authorize o 71 rfl trivial trivial) ?_
  refine .cons (authorize o 72 rfl (zero_access (scratch_access ((distance_in o.before.valid within).trans (temporary_in o.before.valid)))) trivial) ?_
  refine .cons (authorize o 73 rfl trivial trivial) ?_
  refine .cons (authorize o 74 rfl trivial trivial) ?_
  exact .nil

theorem checked_self (o : Start p base l i d code initial) (within : InRange l i (.body (.self n))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.self n)) := by
  refine .cons (authorize o 75 rfl trivial trivial) ?_
  refine .cons (authorize o 76 rfl trivial trivial) ?_
  refine .cons (authorize o 77 rfl trivial trivial) ?_
  refine .cons (authorize o 78 rfl trivial trivial) ?_
  refine .cons (authorize o 79 rfl trivial trivial) ?_
  refine .cons (authorize o 80 rfl trivial (zero_access (scratch_access ((selector_in o.before.valid within).trans (temporary_in o.before.valid))))) ?_
  refine .cons (authorize o 81 rfl trivial trivial) ?_
  refine .cons (authorize o 82 rfl trivial trivial) ?_
  exact .nil

theorem checked_remote (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .remote) := by
  refine .cons (authorize o 83 rfl (work_access o) trivial) ?_
  refine .cons (authorize o 84 rfl trivial trivial) ?_
  refine .cons (authorize o 85 rfl trivial trivial) ?_
  refine .cons (authorize o 86 rfl trivial trivial) ?_
  refine .cons (authorize o 87 rfl trivial trivial) ?_
  exact .nil

theorem checked_slotRoom (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .slotRoom) := by
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  refine .cons (authorize o 89 rfl trivial trivial) ?_
  exact .nil

theorem checked_marker (o : Start p base l i d code initial) (within : InRange l i (.body (.marker j))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.marker j)) := by
  refine .cons (authorize o 90 rfl (peer_access o within 104 (by decide)) trivial) ?_
  refine .cons (authorize o 91 rfl trivial trivial) ?_
  refine .cons (authorize o 92 rfl trivial trivial) ?_
  exact .nil

theorem checked_live (o : Start p base l i d code initial) (within : InRange l i (.body (.live j))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.live j)) := by
  refine .cons (authorize o 93 rfl (peer_access o within 106 (by decide)) trivial) ?_
  refine .cons (authorize o 94 rfl trivial trivial) ?_
  exact .nil

theorem checked_distance (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localIdentityTrace base l.scratch.base ++ log_distanceEvents base) := by
  refine .cons (authorize o 95 rfl (work_access o) trivial) ?_
  refine .cons (authorize o 96 rfl trivial trivial) ?_
  refine .cons (authorize o 97 rfl trivial trivial) ?_
  refine .cons (authorize o 98 rfl trivial trivial) ?_
  exact .nil

theorem checked_matchId (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .matchId) := by
  refine .cons (authorize o 99 rfl trivial trivial) ?_
  exact .nil

theorem checked_put (o : Start p base l i d code initial) (within : InRange l i (.body (.put n))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.put n)) := by
  refine .cons (authorize o 100 rfl trivial trivial) ?_
  refine .cons (authorize o 101 rfl trivial trivial) ?_
  refine .cons (authorize o 102 rfl trivial trivial) ?_
  refine .cons (authorize o 103 rfl trivial trivial) ?_
  refine .cons (authorize o 104 rfl trivial trivial) ?_
  refine .cons (authorize o 105 rfl trivial (zero_access (scratch_access ((selector_in o.before.valid within).trans (temporary_in o.before.valid))))) ?_
  refine .cons (authorize o 106 rfl trivial trivial) ?_
  exact .nil

theorem checked_step (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .step) := by
  refine .cons (authorize o 107 rfl trivial trivial) ?_
  refine .cons (authorize o 108 rfl trivial trivial) ?_
  refine .cons (authorize o 109 rfl trivial trivial) ?_
  exact .nil

theorem checked_done (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .done) := by
  refine .cons (authorize o 110 rfl trivial trivial) ?_
  exact .nil

theorem checked_measure (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (nodes_packEvents base) := by
  refine .cons (authorize o 111 rfl trivial trivial) ?_
  refine .cons (authorize o 112 rfl trivial trivial) ?_
  refine .cons (authorize o 113 rfl trivial trivial) ?_
  refine .cons (authorize o 114 rfl trivial trivial) ?_
  refine .cons (authorize o 115 rfl trivial trivial) ?_
  exact .nil

theorem checked_send (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (nodes_pack_4Events base) := by
  refine .cons (authorize o 116 rfl trivial trivial) ?_
  refine .cons (authorize o 117 rfl trivial trivial) ?_
  refine .cons (authorize o 118 rfl trivial trivial) ?_
  refine .cons (authorize o 119 rfl trivial trivial) ?_
  refine .cons (authorize o 120 rfl trivial trivial) ?_
  exact .nil

theorem checked_leave (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .leave) := by
  refine .cons (authorize o 121 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 122 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 123 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 124 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 125 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 126 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 127 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 128 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 129 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 130 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 131 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 132 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 133 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 134 rfl trivial trivial) ?_
  refine .cons (authorize o 135 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnFindNode.RISCV64
