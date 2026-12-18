import ImportedProofs.Discv5HandleMessage.RISCV64DataAccess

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

theorem tag_zero (v : l.Valid d) (room : offset+1 ≤ 1304) :
    Operand l initial (some (inputStart l offset + 0#64,1)) := by
  rw [BitVec.add_zero]
  exact scratch_access (plain_inside v) offset 1 room

theorem header_allowed (entry : SaveEntry p initial base) (v : l.Valid d) :
    Every (Allowed l base initial) (headTrace base l) := by
  refine .cons (authorize entry 14 rfl trivial trivial) ?_
  refine .cons (authorize entry 15 rfl trivial trivial) ?_
  refine .cons (authorize entry 16 rfl trivial trivial) ?_
  refine .cons (authorize entry 17 rfl trivial trivial) ?_
  refine .cons (authorize entry 18 rfl (scratch_access (plain_inside v) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 19 rfl trivial trivial) ?_
  refine .cons (authorize entry 20 rfl trivial trivial) ?_
  exact .nil

theorem body_allowed (entry : SaveEntry p initial base) (v : l.Valid d)
    (room : offset+1 ≤ 1304) :
    Every (Allowed l base initial) (toBody base l offset) := by
  refine .cons (authorize entry 14 rfl trivial trivial) ?_
  refine .cons (authorize entry 15 rfl trivial trivial) ?_
  refine .cons (authorize entry 16 rfl trivial trivial) ?_
  refine .cons (authorize entry 17 rfl trivial trivial) ?_
  refine .cons (authorize entry 18 rfl (scratch_access (plain_inside v) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 19 rfl trivial trivial) ?_
  refine .cons (authorize entry 20 rfl trivial trivial) ?_
  refine .cons (authorize entry 21 rfl (scratch_access (plain_inside v) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 22 rfl trivial trivial) ?_
  refine .cons (authorize entry 23 rfl (tag_zero v room) trivial) ?_
  refine .cons (authorize entry 24 rfl trivial trivial) ?_
  refine .cons (authorize entry 25 rfl trivial trivial) ?_
  refine .cons (authorize entry 26 rfl trivial trivial) ?_
  refine .cons (authorize entry 27 rfl trivial trivial) ?_
  refine .cons (authorize entry 28 rfl trivial (scratch_access (encoded_inside v) 16 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 29 rfl trivial trivial) ?_
  refine .cons (authorize entry 30 rfl trivial (scratch_access (encoded_inside v) 0 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 31 rfl trivial trivial) ?_
  refine .cons (authorize entry 32 rfl trivial (scratch_access (encoded_inside v) 8 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 33 rfl trivial trivial) ?_
  refine .cons (authorize entry 34 rfl trivial trivial) ?_
  refine .cons (authorize entry 35 rfl trivial trivial) ?_
  refine .cons (authorize entry 36 rfl trivial trivial) ?_
  exact .nil

theorem decoder_allowed (entry : SaveEntry p initial base) (v : l.Valid d) :
    Every (Allowed l base initial) (toDecoder base l) := by
  refine .cons (authorize entry 37 rfl trivial trivial) ?_
  refine .cons (authorize entry 38 rfl trivial trivial) ?_
  refine .cons (authorize entry 39 rfl trivial trivial) ?_
  refine .cons (authorize entry 40 rfl trivial trivial) ?_
  refine .cons (authorize entry 41 rfl trivial trivial) ?_
  refine .cons (authorize entry 42 rfl trivial (scratch_access (items_inside v) 0 8 (by exact of_decide_eq_true rfl))) ?_
  refine .cons (authorize entry 43 rfl trivial trivial) ?_
  refine .cons (authorize entry 44 rfl trivial trivial) ?_
  exact .nil

theorem malformed_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (decodeFailedTrace base) := by
  refine .cons (authorize entry 45 rfl trivial trivial) ?_
  exact .nil

theorem root_allowed (entry : SaveEntry p initial base) (v : l.Valid d) :
    Every (Allowed l base initial) (rootTrace base l) := by
  refine .cons (authorize entry 46 rfl trivial trivial) ?_
  refine .cons (authorize entry 47 rfl trivial trivial) ?_
  refine .cons (authorize entry 48 rfl trivial trivial) ?_
  refine .cons (authorize entry 49 rfl (scratch_access (items_inside v) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 50 rfl trivial trivial) ?_
  refine .cons (authorize entry 51 rfl (scratch_access (row_inside v 0 (by decide)) 0 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 52 rfl trivial trivial) ?_
  refine .cons (authorize entry 53 rfl trivial trivial) ?_
  exact .nil

theorem lookup_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (lookupTrace base) := by
  refine .cons (authorize entry 54 rfl trivial trivial) ?_
  refine .cons (authorize entry 55 rfl trivial trivial) ?_
  refine .cons (authorize entry 56 rfl trivial trivial) ?_
  exact .nil

theorem missing_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (missingIdTrace base) := by
  refine .cons (authorize entry 57 rfl trivial trivial) ?_
  exact .nil

theorem kind_allowed (entry : SaveEntry p initial base) (v : l.Valid d) :
    Every (Allowed l base initial) (kindTrace base (row l 1)) := by
  refine .cons (authorize entry 57 rfl trivial trivial) ?_
  refine .cons (authorize entry 58 rfl trivial trivial) ?_
  refine .cons (authorize entry 59 rfl (scratch_access (row_inside v 1 (by decide)) 0 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 60 rfl trivial trivial) ?_
  refine .cons (authorize entry 61 rfl trivial trivial) ?_
  exact .nil

theorem field_allowed (entry : SaveEntry p initial base) (v : l.Valid d) :
    Every (Allowed l base initial) (fieldTrace base (row l 1)) := by
  refine .cons (authorize entry 57 rfl trivial trivial) ?_
  refine .cons (authorize entry 58 rfl trivial trivial) ?_
  refine .cons (authorize entry 59 rfl (scratch_access (row_inside v 1 (by decide)) 0 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 60 rfl trivial trivial) ?_
  refine .cons (authorize entry 61 rfl trivial trivial) ?_
  refine .cons (authorize entry 62 rfl (scratch_access (row_inside v 1 (by decide)) 16 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 63 rfl trivial trivial) ?_
  refine .cons (authorize entry 64 rfl trivial trivial) ?_
  exact .nil

theorem identifier_allowed (entry : SaveEntry p initial base) (v : l.Valid d) :
    Every (Allowed l base initial) (toIdentifier base l) := by
  refine .cons (authorize entry 65 rfl trivial (id_access v 72 (by decide))) ?_
  refine .cons (authorize entry 66 rfl trivial (id_access v 64 (by decide))) ?_
  refine .cons (authorize entry 67 rfl trivial trivial) ?_
  refine .cons (authorize entry 68 rfl (scratch_access (row_inside v 1 (by decide)) 8 8 (by exact of_decide_eq_true rfl)) trivial) ?_
  refine .cons (authorize entry 69 rfl trivial trivial) ?_
  refine .cons (authorize entry 70 rfl trivial trivial) ?_
  refine .cons (authorize entry 71 rfl trivial trivial) ?_
  refine .cons (authorize entry 72 rfl trivial trivial) ?_
  refine .cons (authorize entry 73 rfl trivial trivial) ?_
  refine .cons (authorize entry 74 rfl trivial trivial) ?_
  exact .nil

end Discv5.HandleMessage.RISCV64
