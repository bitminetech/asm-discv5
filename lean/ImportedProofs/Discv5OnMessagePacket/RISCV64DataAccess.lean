import ImportedProofs.Discv5OnMessagePacket.RISCV64StackAccess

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

theorem calls_allowed (entry : SaveEntry p initial base) (port : Port) :
    Every (Allowed l base initial) (callTrace base port) := by
  cases port with
  | session =>
    refine .cons (authorize entry 14 rfl trivial trivial) ?_
    refine .cons (authorize entry 15 rfl trivial trivial) ?_
    refine .cons (authorize entry 16 rfl trivial trivial) ?_
    refine .cons (authorize entry 17 rfl trivial trivial) ?_
    refine .cons (authorize entry 18 rfl trivial trivial) ?_
    refine .cons (authorize entry 19 rfl trivial trivial) ?_
    exact .nil
  | decrypt =>
    refine .cons (authorize entry 21 rfl trivial trivial) ?_
    refine .cons (authorize entry 22 rfl trivial trivial) ?_
    refine .cons (authorize entry 23 rfl trivial trivial) ?_
    refine .cons (authorize entry 24 rfl trivial trivial) ?_
    refine .cons (authorize entry 25 rfl trivial trivial) ?_
    refine .cons (authorize entry 26 rfl trivial trivial) ?_
    refine .cons (authorize entry 27 rfl trivial trivial) ?_
    refine .cons (authorize entry 28 rfl trivial trivial) ?_
    refine .cons (authorize entry 29 rfl trivial trivial) ?_
    refine .cons (authorize entry 30 rfl trivial trivial) ?_
    exact .nil
  | dispatch =>
    refine .cons (authorize entry 35 rfl trivial trivial) ?_
    refine .cons (authorize entry 36 rfl trivial trivial) ?_
    exact .nil
  | probe =>
    refine .cons (authorize entry 38 rfl trivial trivial) ?_
    refine .cons (authorize entry 39 rfl trivial trivial) ?_
    refine .cons (authorize entry 40 rfl trivial trivial) ?_
    refine .cons (authorize entry 41 rfl trivial trivial) ?_
    refine .cons (authorize entry 42 rfl trivial trivial) ?_
    exact .nil
  | allocate =>
    refine .cons (authorize entry 45 rfl trivial trivial) ?_
    refine .cons (authorize entry 46 rfl trivial trivial) ?_
    refine .cons (authorize entry 47 rfl trivial trivial) ?_
    refine .cons (authorize entry 48 rfl trivial trivial) ?_
    refine .cons (authorize entry 49 rfl trivial trivial) ?_
    exact .nil
  | create =>
    refine .cons (authorize entry 50 rfl trivial trivial) ?_
    refine .cons (authorize entry 51 rfl trivial trivial) ?_
    refine .cons (authorize entry 52 rfl trivial trivial) ?_
    refine .cons (authorize entry 53 rfl trivial trivial) ?_
    exact .nil
  | send =>
    refine .cons (authorize entry 54 rfl trivial trivial) ?_
    refine .cons (authorize entry 55 rfl trivial trivial) ?_
    refine .cons (authorize entry 56 rfl trivial trivial) ?_
    exact .nil

theorem update_allowed (entry : SaveEntry p initial base) (v : l.Valid d) {k : Nat} (h : k < 256) :
    Every (Allowed l base initial) (updateEvents base l.scratch.base (l.slot k).base) := by
  have clock : Operand l initial (some (l.scratch.base + BitVec.ofNat 64 24,8)) := by
    intro j hj
    apply Or.inr
    apply Or.inl
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)
  have stamp : Operand l initial (some ((l.slot k).base + 64,8)) := by
    intro j hj
    have inside := (SendMessage.Layout.field_state v h).1
    exact Or.inr (Or.inr (inside.2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ inside.1 j hj)))
  refine .cons (authorize entry 32 rfl clock trivial) ?_
  refine .cons (authorize entry 33 rfl trivial trivial) ?_
  refine .cons (authorize entry 34 rfl trivial stamp) ?_
  exact .nil

theorem key_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (noSessionTrace base) := by
  refine .cons (authorize entry 20 rfl trivial trivial) ?_
  exact .nil

theorem tag_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (badTagTrace base) := by
  refine .cons (authorize entry 31 rfl trivial trivial) ?_
  exact .nil

theorem slot_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) (keepSlotTrace base ++ hasSlotTrace base) := by
  refine .cons (authorize entry 43 rfl trivial trivial) ?_
  refine .cons (authorize entry 44 rfl trivial trivial) ?_
  exact .nil

theorem join_allowed (entry : SaveEntry p initial base) :
    Every (Allowed l base initial) ([observed initial (sitePC base 37) (siteAt 37)]) := by
  refine .cons (authorize entry 37 rfl trivial trivial) ?_
  exact .nil

end Discv5.OnMessagePacket.RISCV64
