import ImportedProofs.Discv5OnMessagePacket.RISCV64Permission

namespace Discv5.OnMessagePacket.RISCV64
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

variable {l : Layout}
variable {p : Placement} {base stop : Address} {s : Machine}

variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

theorem prologue_allowed (entry : SaveEntry p initial base) (valid : (localStack initial).Valid) :
    Every (Allowed l base initial) (beginTrace base initial) := by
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
  refine .cons (authorize entry 57 rfl (frame_access valid 0 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 58 rfl (frame_access valid 8 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 59 rfl (frame_access valid 16 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 60 rfl (frame_access valid 24 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 61 rfl (frame_access valid 32 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 62 rfl (frame_access valid 40 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 63 rfl (frame_access valid 48 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 64 rfl (frame_access valid 56 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 65 rfl (frame_access valid 64 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 66 rfl (frame_access valid 72 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 67 rfl (frame_access valid 80 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 68 rfl (frame_access valid 88 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 69 rfl (frame_access valid 96 8 (by change _ ≤ 112; decide)) trivial) ?_
  refine .cons (authorize entry 70 rfl trivial trivial) ?_
  refine .cons (authorize entry 71 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnMessagePacket.RISCV64
