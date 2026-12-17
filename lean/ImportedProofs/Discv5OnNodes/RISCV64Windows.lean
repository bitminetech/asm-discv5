import ImportedProofs.Discv5OnNodes.RISCV64Addressing

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open SendMessage (Every)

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
  refine .cons (authorize o 14 rfl trivial trivial) ?_
  exact .nil

theorem checked_idSize (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .idSize) := by
  refine .cons (authorize o 15 rfl (size_access o) trivial) ?_
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  exact .nil

theorem checked_totalField (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (msg_fieldEvents base) := by
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  exact .nil

theorem checked_totalItem (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (item_uintEvents base) := by
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  exact .nil

theorem checked_totalTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .totalTest) := by
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveCount (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .saveCount) := by
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  exact .nil

theorem checked_recordsField (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (msg_field_2Events base) := by
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  exact .nil

theorem checked_present (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .present) := by
  refine .cons (authorize o 28 rfl trivial trivial) ?_
  exact .nil

theorem checked_kind (o : Start p base l i d code initial) (within : InRange l i (.body .kind)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .kind) := by
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl (descriptor_access o within 0 (by decide)) trivial) ?_
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  exact .nil

theorem checked_saveRoot (_o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .saveRoot) := by
  exact .nil

theorem checked_loadId (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (load_beEvents base) := by
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  exact .nil

theorem checked_identify (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (request_matchEvents base) := by
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  exact .nil

theorem checked_matchTest (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .matchTest) := by
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  exact .nil

theorem checked_select (o : Start p base l i d code initial) (within : InRange l i (.body .select)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .select) := by
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  refine .cons (authorize o 44 rfl (request_access o within 126 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  exact .nil

theorem checked_activate (o : Start p base l i d code initial) (within : InRange l i (.body .activate)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .activate) := by
  rw [localTrace]
  split
  · refine .cons (authorize o 47 rfl (request_access o within 127 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 48 rfl trivial trivial) ?_
    refine .cons (authorize o 49 rfl trivial trivial) ?_
    refine .cons (authorize o 50 rfl (meta_access o 8 (by decide)) trivial) ?_
    refine .cons (authorize o 51 rfl trivial trivial) ?_
    refine .cons (authorize o 52 rfl trivial trivial) ?_
    refine .cons (authorize o 53 rfl trivial trivial) ?_
    refine .cons (authorize o 54 rfl trivial trivial) ?_
    refine .cons (authorize o 55 rfl (flag_access o) trivial) ?_
    refine .cons (authorize o 56 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize o 47 rfl (request_access o within 127 1 (by decide) (by decide)) trivial) ?_
    refine .cons (authorize o 48 rfl trivial trivial) ?_
    refine .cons (authorize o 49 rfl trivial trivial) ?_
    refine .cons (authorize o 50 rfl (meta_access o 8 (by decide)) trivial) ?_
    refine .cons (authorize o 51 rfl trivial trivial) ?_
    refine .cons (authorize o 52 rfl trivial trivial) ?_
    refine .cons (authorize o 53 rfl trivial trivial) ?_
    refine .cons (authorize o 54 rfl trivial trivial) ?_
    refine .cons (authorize o 55 rfl (flag_access o) trivial) ?_
    refine .cons (authorize o 56 rfl trivial trivial) ?_
    refine .cons (authorize o 57 rfl trivial trivial) ?_
    exact .nil

theorem checked_prepare (o : Start p base l i d code initial) (within : InRange l i (.body .prepare)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .prepare) := by
  refine .cons (authorize o 58 rfl trivial trivial) ?_
  refine .cons (authorize o 59 rfl trivial trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl (header_access o) trivial) ?_
  refine .cons (authorize o 62 rfl trivial trivial) ?_
  refine .cons (authorize o 63 rfl trivial trivial) ?_
  refine .cons (authorize o 64 rfl trivial trivial) ?_
  refine .cons (authorize o 65 rfl (descriptor_access o within 24 (by decide)) trivial) ?_
  refine .cons (authorize o 66 rfl trivial trivial) ?_
  refine .cons (authorize o 67 rfl trivial trivial) ?_
  exact .nil

theorem checked_inspect (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .inspect) := by
  refine .cons (authorize o 68 rfl trivial trivial) ?_
  exact .nil

theorem checked_advance (o : Start p base l i d code initial) (within : InRange l i (.body (.advance j))) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i (.advance j)) := by
  refine .cons (authorize o 69 rfl trivial trivial) ?_
  refine .cons (authorize o 70 rfl trivial trivial) ?_
  refine .cons (authorize o 71 rfl (span_access o within) trivial) ?_
  refine .cons (authorize o 72 rfl trivial trivial) ?_
  exact .nil

theorem checked_visit (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (nodes_recordEvents base) := by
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
  refine .cons (authorize o 88 rfl trivial trivial) ?_
  refine .cons (authorize o 89 rfl trivial trivial) ?_
  refine .cons (authorize o 90 rfl trivial trivial) ?_
  refine .cons (authorize o 91 rfl trivial trivial) ?_
  refine .cons (authorize o 92 rfl trivial trivial) ?_
  exact .nil

theorem checked_again (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .again) := by
  refine .cons (authorize o 93 rfl trivial trivial) ?_
  exact .nil

theorem checked_known (o : Start p base l i d code initial) (within : InRange l i (.body .known)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .known) := by
  refine .cons (authorize o 94 rfl (request_access o within 138 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 95 rfl trivial trivial) ?_
  exact .nil

theorem checked_setLimit (o : Start p base l i d code initial) (within : InRange l i (.body .setLimit)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .setLimit) := by
  rw [localTrace]
  split <;> split
  · refine .cons (authorize o 96 rfl trivial trivial) ?_
    refine .cons (authorize o 97 rfl trivial trivial) ?_
    refine .cons (authorize o 98 rfl trivial trivial) ?_
    refine .cons (authorize o 99 rfl trivial trivial) ?_
    refine .cons (authorize o 100 rfl trivial trivial) ?_
    refine .cons (authorize o 101 rfl trivial (request_access o within 138 1 (by decide) (by decide))) ?_
    exact .nil
  · refine .cons (authorize o 96 rfl trivial trivial) ?_
    refine .cons (authorize o 97 rfl trivial trivial) ?_
    refine .cons (authorize o 98 rfl trivial trivial) ?_
    refine .cons (authorize o 99 rfl trivial trivial) ?_
    refine .cons (authorize o 101 rfl trivial (request_access o within 138 1 (by decide) (by decide))) ?_
    exact .nil
  · refine .cons (authorize o 96 rfl trivial trivial) ?_
    refine .cons (authorize o 97 rfl trivial trivial) ?_
    refine .cons (authorize o 99 rfl trivial trivial) ?_
    refine .cons (authorize o 100 rfl trivial trivial) ?_
    refine .cons (authorize o 101 rfl trivial (request_access o within 138 1 (by decide) (by decide))) ?_
    exact .nil
  · refine .cons (authorize o 96 rfl trivial trivial) ?_
    refine .cons (authorize o 97 rfl trivial trivial) ?_
    refine .cons (authorize o 99 rfl trivial trivial) ?_
    refine .cons (authorize o 101 rfl trivial (request_access o within 138 1 (by decide) (by decide))) ?_
    exact .nil

theorem checked_increase (o : Start p base l i d code initial) (within : InRange l i (.body .increase)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .increase) := by
  refine .cons (authorize o 102 rfl (request_access o within 137 1 (by decide) (by decide)) trivial) ?_
  refine .cons (authorize o 103 rfl trivial trivial) ?_
  refine .cons (authorize o 104 rfl trivial (request_access o within 137 1 (by decide) (by decide))) ?_
  refine .cons (authorize o 105 rfl trivial trivial) ?_
  exact .nil

theorem checked_retire (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (request_endEvents base) := by
  refine .cons (authorize o 106 rfl trivial trivial) ?_
  refine .cons (authorize o 107 rfl trivial trivial) ?_
  refine .cons (authorize o 108 rfl trivial trivial) ?_
  refine .cons (authorize o 109 rfl trivial trivial) ?_
  exact .nil

theorem checked_afterEnd (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .afterEnd) := by
  refine .cons (authorize o 110 rfl trivial trivial) ?_
  exact .nil

theorem checked_extend (o : Start p base l i d code initial) (within : InRange l i (.body .extend)) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .extend) := by
  refine .cons (authorize o 111 rfl (meta_access o 24 (by decide)) trivial) ?_
  refine .cons (authorize o 112 rfl trivial trivial) ?_
  refine .cons (authorize o 113 rfl trivial (request_access o within 128 8 (by decide) (by decide))) ?_
  exact .nil

theorem checked_leave (o : Start p base l i d code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial l i .leave) := by
  refine .cons (authorize o 114 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 115 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 116 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 117 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 118 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 119 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 120 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 121 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 122 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 123 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 124 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 125 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 126 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 127 rfl trivial trivial) ?_
  refine .cons (authorize o 128 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnNodes.RISCV64
