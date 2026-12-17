import ImportedProofs.Discv5NodesPack.RISCV64Access

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

open SendMessage (Every)

theorem checked_enter (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial .enter) := by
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
  refine .cons (authorize o 17 rfl trivial trivial) ?_
  refine .cons (authorize o 18 rfl trivial trivial) ?_
  refine .cons (authorize o 19 rfl trivial trivial) ?_
  exact .nil

theorem checked_beginGroup (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial .beginGroup) := by
  refine .cons (authorize o 20 rfl trivial trivial) ?_
  refine .cons (authorize o 21 rfl trivial trivial) ?_
  exact .nil

theorem checked_atEnd (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial .atEnd) := by
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  exact .nil

theorem checked_count (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial .count) := by
  refine .cons (authorize o 37 rfl trivial trivial) ?_
  refine .cons (authorize o 38 rfl trivial trivial) ?_
  exact .nil

theorem checked_repeat (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial .repeat) := by
  refine .cons (authorize o 45 rfl trivial trivial) ?_
  exact .nil

theorem checked_finish (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (localTrace base initial .finish) := by
  refine .cons (authorize o 46 rfl trivial trivial) ?_
  refine .cons (authorize o 47 rfl (frame_access o 0 8 (by decide)) trivial) ?_
  refine .cons (authorize o 48 rfl (frame_access o 8 8 (by decide)) trivial) ?_
  refine .cons (authorize o 49 rfl (frame_access o 16 8 (by decide)) trivial) ?_
  refine .cons (authorize o 50 rfl (frame_access o 24 8 (by decide)) trivial) ?_
  refine .cons (authorize o 51 rfl (frame_access o 32 8 (by decide)) trivial) ?_
  refine .cons (authorize o 52 rfl (frame_access o 40 8 (by decide)) trivial) ?_
  refine .cons (authorize o 53 rfl (frame_access o 48 8 (by decide)) trivial) ?_
  refine .cons (authorize o 54 rfl (frame_access o 56 8 (by decide)) trivial) ?_
  refine .cons (authorize o 55 rfl (frame_access o 64 8 (by decide)) trivial) ?_
  refine .cons (authorize o 56 rfl (frame_access o 72 8 (by decide)) trivial) ?_
  refine .cons (authorize o 57 rfl (frame_access o 80 8 (by decide)) trivial) ?_
  refine .cons (authorize o 58 rfl (frame_access o 88 8 (by decide)) trivial) ?_
  refine .cons (authorize o 59 rfl (frame_access o 96 8 (by decide)) trivial) ?_
  refine .cons (authorize o 60 rfl trivial trivial) ?_
  refine .cons (authorize o 61 rfl trivial trivial) ?_
  exact .nil

theorem checked_read (o : Start p base l I R flag code initial) {k : Nat} (fit : k < 16) :
    Every (Authorized l (callerCode base).Contains) (recordTrace base l k) := by
  refine .cons (authorize o 22 rfl trivial trivial) ?_
  refine .cons (authorize o 23 rfl trivial trivial) ?_
  refine .cons (authorize o 24 rfl trivial trivial) ?_
  refine .cons (authorize o 25 rfl trivial trivial) ?_
  refine .cons (authorize o 26 rfl trivial trivial) ?_
  refine .cons (authorize o 27 rfl trivial trivial) ?_
  refine .cons (authorize o 28 rfl (cell_access o fit) trivial) ?_
  refine .cons (authorize o 29 rfl trivial trivial) ?_
  refine .cons (authorize o 30 rfl trivial trivial) ?_
  exact .nil

theorem checked_accepted (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (continueTrace base true) := by
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  refine .cons (authorize o 34 rfl trivial trivial) ?_
  refine .cons (authorize o 35 rfl trivial trivial) ?_
  refine .cons (authorize o 36 rfl trivial trivial) ?_
  exact .nil

theorem checked_rejected (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (continueTrace base false) := by
  refine .cons (authorize o 31 rfl trivial trivial) ?_
  refine .cons (authorize o 32 rfl trivial trivial) ?_
  refine .cons (authorize o 33 rfl trivial trivial) ?_
  exact .nil

theorem checked_emit (o : Start p base l I R flag code initial) :
    Every (Authorized l (callerCode base).Contains) (emitTrace base) := by
  refine .cons (authorize o 39 rfl trivial trivial) ?_
  refine .cons (authorize o 40 rfl trivial trivial) ?_
  refine .cons (authorize o 41 rfl trivial trivial) ?_
  refine .cons (authorize o 42 rfl trivial trivial) ?_
  refine .cons (authorize o 43 rfl trivial trivial) ?_
  refine .cons (authorize o 44 rfl trivial trivial) ?_
  exact .nil

end Discv5.NodesPack.RISCV64
