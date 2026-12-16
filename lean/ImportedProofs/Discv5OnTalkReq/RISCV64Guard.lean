import ImportedProofs.Discv5OnTalkReq.RISCV64Access

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
open SendMessage (Layout Input Word)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every)

theorem checked (o : Start p base l i id code initial) :
    Every (Authorized l id (callerCode base).Contains)
      ((startTrace base initial) ++ (middle base l id) ++ (exitTrace initial base)) := by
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
  refine .cons (authorize o 16 rfl trivial trivial) ?_
  refine .cons (authorize o 17 rfl trivial (byte_access l id)) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  refine .cons (authorize o 22 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 23 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 24 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 25 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 26 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 27 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 28 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 29 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 30 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 31 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 32 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 33 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 34 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnTalkReq.RISCV64
