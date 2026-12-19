import ImportedProofs.Discv5OnHandshake.AllAccess
import ImportedProofs.Discv5OnHandshake.RISCV64StackAccess

namespace Discv5.OnHandshake.RISCV64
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

open OnMessagePacket (resumeSP saveDepth marker marker_inside)

theorem calls_allowed (entry : SaveEntry p initial base) (port : Port) :
    Every (Allowed l base initial) (callTrace base port) := by
  cases port with
  | probe =>
    refine .cons (authorize entry 16 rfl trivial trivial) ?_
    refine .cons (authorize entry 17 rfl trivial trivial) ?_
    refine .cons (authorize entry 18 rfl trivial trivial) ?_
    refine .cons (authorize entry 19 rfl trivial trivial) ?_
    refine .cons (authorize entry 20 rfl trivial trivial) ?_
    exact .nil
  | decode =>
    refine .cons (authorize entry 32 rfl trivial trivial) ?_
    refine .cons (authorize entry 33 rfl trivial trivial) ?_
    refine .cons (authorize entry 34 rfl trivial trivial) ?_
    refine .cons (authorize entry 35 rfl trivial trivial) ?_
    refine .cons (authorize entry 36 rfl trivial trivial) ?_
    exact .nil
  | equal =>
    refine .cons (authorize entry 38 rfl trivial trivial) ?_
    refine .cons (authorize entry 39 rfl trivial trivial) ?_
    refine .cons (authorize entry 40 rfl trivial trivial) ?_
    refine .cons (authorize entry 41 rfl trivial trivial) ?_
    refine .cons (authorize entry 42 rfl trivial trivial) ?_
    refine .cons (authorize entry 43 rfl trivial trivial) ?_
    exact .nil
  | node =>
    refine .cons (authorize entry 50 rfl trivial trivial) ?_
    refine .cons (authorize entry 51 rfl trivial trivial) ?_
    refine .cons (authorize entry 52 rfl trivial trivial) ?_
    exact .nil
  | verify =>
    refine .cons (authorize entry 55 rfl trivial trivial) ?_
    refine .cons (authorize entry 56 rfl trivial trivial) ?_
    refine .cons (authorize entry 57 rfl trivial trivial) ?_
    refine .cons (authorize entry 58 rfl trivial trivial) ?_
    refine .cons (authorize entry 59 rfl trivial trivial) ?_
    refine .cons (authorize entry 60 rfl trivial trivial) ?_
    refine .cons (authorize entry 61 rfl trivial trivial) ?_
    refine .cons (authorize entry 62 rfl trivial trivial) ?_
    exact .nil
  | sender =>
    refine .cons (authorize entry 70 rfl trivial trivial) ?_
    refine .cons (authorize entry 71 rfl trivial trivial) ?_
    refine .cons (authorize entry 72 rfl trivial trivial) ?_
    refine .cons (authorize entry 73 rfl trivial trivial) ?_
    refine .cons (authorize entry 74 rfl trivial trivial) ?_
    refine .cons (authorize entry 75 rfl trivial trivial) ?_
    exact .nil
  | recipient =>
    refine .cons (authorize entry 76 rfl trivial trivial) ?_
    refine .cons (authorize entry 77 rfl trivial trivial) ?_
    refine .cons (authorize entry 78 rfl trivial trivial) ?_
    exact .nil
  | derive =>
    refine .cons (authorize entry 79 rfl trivial trivial) ?_
    refine .cons (authorize entry 80 rfl trivial trivial) ?_
    refine .cons (authorize entry 81 rfl trivial trivial) ?_
    refine .cons (authorize entry 82 rfl trivial trivial) ?_
    refine .cons (authorize entry 83 rfl trivial trivial) ?_
    refine .cons (authorize entry 84 rfl trivial trivial) ?_
    refine .cons (authorize entry 85 rfl trivial trivial) ?_
    refine .cons (authorize entry 86 rfl trivial trivial) ?_
    refine .cons (authorize entry 87 rfl trivial trivial) ?_
    refine .cons (authorize entry 88 rfl trivial trivial) ?_
    exact .nil
  | openMessage =>
    refine .cons (authorize entry 90 rfl trivial trivial) ?_
    refine .cons (authorize entry 91 rfl trivial trivial) ?_
    refine .cons (authorize entry 92 rfl trivial trivial) ?_
    refine .cons (authorize entry 93 rfl trivial trivial) ?_
    refine .cons (authorize entry 94 rfl trivial trivial) ?_
    refine .cons (authorize entry 95 rfl trivial trivial) ?_
    refine .cons (authorize entry 96 rfl trivial trivial) ?_
    refine .cons (authorize entry 97 rfl trivial trivial) ?_
    refine .cons (authorize entry 98 rfl trivial trivial) ?_
    refine .cons (authorize entry 99 rfl trivial trivial) ?_
    refine .cons (authorize entry 100 rfl trivial trivial) ?_
    exact .nil
  | put =>
    refine .cons (authorize entry 102 rfl trivial trivial) ?_
    refine .cons (authorize entry 103 rfl trivial trivial) ?_
    refine .cons (authorize entry 104 rfl trivial trivial) ?_
    refine .cons (authorize entry 105 rfl trivial trivial) ?_
    refine .cons (authorize entry 106 rfl trivial trivial) ?_
    refine .cons (authorize entry 107 rfl trivial trivial) ?_
    refine .cons (authorize entry 108 rfl trivial trivial) ?_
    refine .cons (authorize entry 109 rfl trivial trivial) ?_
    refine .cons (authorize entry 110 rfl trivial trivial) ?_
    refine .cons (authorize entry 111 rfl trivial trivial) ?_
    exact .nil
  | add =>
    refine .cons (authorize entry 114 rfl trivial trivial) ?_
    refine .cons (authorize entry 115 rfl trivial trivial) ?_
    refine .cons (authorize entry 116 rfl trivial trivial) ?_
    refine .cons (authorize entry 117 rfl trivial trivial) ?_
    refine .cons (authorize entry 118 rfl trivial trivial) ?_
    refine .cons (authorize entry 119 rfl trivial trivial) ?_
    exact .nil
  | dispatch =>
    refine .cons (authorize entry 120 rfl trivial trivial) ?_
    refine .cons (authorize entry 121 rfl trivial trivial) ?_
    exact .nil

theorem scratch_word (v : l.Valid d) (k : Nat) (bound : k + 8 ≤ 23776) :
    Operand l initial (some (l.scratch.base + BitVec.ofNat 64 k,8)) := by
  have room := v.room
  intro j hj
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by omega)

theorem zero_word (v : l.Valid d) (k : Nat) (h : k + 8 ≤ 23776) :
    Operand l initial (some (l.scratch.base + BitVec.ofNat 64 k + 0#64,8)) := by
  rw [BitVec.add_zero]
  exact scratch_word v k h

theorem marker_word (v : l.Valid d) {j : Nat} (hj : j < 32) :
    Operand l initial (some ((marker l j).base,8)) := by
  have inside := marker_inside v hj
  intro k hk
  exact .inr (.inr (inside.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ inside.1 _ hk)))

theorem local_permitted (entry : SaveEntry p initial base) (v : l.Valid d)
    (valid : (localStack initial).Valid) :
    (plan base l initial).Permissions (Allowed l base initial) := by
  refine ⟨?_,calls_allowed entry,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,restore_allowed entry valid⟩
  · unfold plan entryTrace
    apply Every.append (prologue_allowed entry valid)
    refine .cons (authorize entry 14 rfl trivial trivial) ?_
    refine .cons (authorize entry 15 rfl (scratch_word v 8 (by decide)) trivial) ?_
    exact .nil
  · refine .cons (authorize entry 21 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 22 rfl trivial trivial) ?_
    refine .cons (authorize entry 23 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 24 rfl (scratch_word v 352 (by decide)) trivial) ?_
    refine .cons (authorize entry 25 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 26 rfl trivial trivial) ?_
    refine .cons (authorize entry 27 rfl trivial trivial) ?_
    refine .cons (authorize entry 28 rfl trivial trivial) ?_
    refine .cons (authorize entry 29 rfl trivial trivial) ?_
    refine .cons (authorize entry 30 rfl trivial trivial) ?_
    refine .cons (authorize entry 31 rfl trivial (zero_word v 13536 (by decide))) ?_
    exact .nil
  · refine .cons (authorize entry 37 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 44 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 45 rfl trivial trivial) ?_
    refine .cons (authorize entry 46 rfl trivial trivial) ?_
    refine .cons (authorize entry 47 rfl trivial trivial) ?_
    refine .cons (authorize entry 48 rfl trivial trivial) ?_
    refine .cons (authorize entry 49 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 53 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 54 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 63 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 64 rfl trivial trivial) ?_
    refine .cons (authorize entry 65 rfl trivial trivial) ?_
    refine .cons (authorize entry 66 rfl trivial trivial) ?_
    refine .cons (authorize entry 67 rfl (zero_word v 11016 (by decide)) trivial) ?_
    refine .cons (authorize entry 68 rfl trivial trivial) ?_
    refine .cons (authorize entry 69 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 89 rfl trivial trivial) ?_
    exact .nil
  · refine .cons (authorize entry 101 rfl trivial trivial) ?_
    exact .nil
  · intro j hj
    refine .cons (authorize entry 112 rfl trivial (marker_word v hj)) ?_
    exact .nil
  · refine .cons (authorize entry 113 rfl trivial trivial) ?_
    exact .nil

end Discv5.OnHandshake.RISCV64
