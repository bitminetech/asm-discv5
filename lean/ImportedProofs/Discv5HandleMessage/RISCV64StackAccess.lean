import ImportedProofs.Discv5HandleMessage.RISCV64Permission

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem prologue_allowed (entry : SaveEntry p initial base) (valid : (localStack initial).Valid) :
    Every (Allowed l base initial) (prologue base initial) := by
  refine .cons (authorize entry 0 (by rw [show sitePC base 0 = base from BitVec.add_zero _]; rfl) trivial trivial) ?_
  refine .cons (authorize entry 1 rfl trivial (frame_access valid 0 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 2 rfl trivial (frame_access valid 8 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 3 rfl trivial (frame_access valid 16 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 4 rfl trivial (frame_access valid 24 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 5 rfl trivial (frame_access valid 32 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 6 rfl trivial (frame_access valid 40 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 7 rfl trivial (frame_access valid 48 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 8 rfl trivial (frame_access valid 56 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 9 rfl trivial (frame_access valid 64 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 10 rfl trivial (frame_access valid 72 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 11 rfl trivial (frame_access valid 80 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 12 rfl trivial (frame_access valid 88 8 (by change _ ≤ 112; decide))) ?_
  refine .cons (authorize entry 13 rfl trivial (frame_access valid 96 8 (by change _ ≤ 112; decide))) ?_
  exact .nil

theorem restore_allowed (entry : SaveEntry p initial base) (valid : (localStack initial).Valid) :
    Every (Allowed l base initial) (exitTrace initial base) := by
  refine .cons (authorize entry 95 rfl (frame_access valid 0 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 96 rfl (frame_access valid 8 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 97 rfl (frame_access valid 16 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 98 rfl (frame_access valid 24 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 99 rfl (frame_access valid 32 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 100 rfl (frame_access valid 40 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 101 rfl (frame_access valid 48 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 102 rfl (frame_access valid 56 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 103 rfl (frame_access valid 64 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 104 rfl (frame_access valid 72 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 105 rfl (frame_access valid 80 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 106 rfl (frame_access valid 88 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 107 rfl (frame_access valid 96 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 108 rfl trivial trivial) ?_
  refine .cons (authorize entry 109 rfl trivial trivial) ?_
  exact .nil

end Discv5.HandleMessage.RISCV64
