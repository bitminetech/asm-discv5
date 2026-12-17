import ImportedProofs.Discv5OnFindNode.RISCV64Travel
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

theorem travel_beginMembers (base word : Address) (s : Machine) :
    Travel s (beginMembersState base word s) := by
  unfold beginMembersState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))))

theorem travel_slotRoom (base pos : Address) (s : Machine) :
    Travel s (slotRoomState base pos s) := by
  unfold slotRoomState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_marked (base : Address) (v : BitVec 8) (s : Machine) :
    Travel s (marked base v s) := by
  unfold marked
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _)))

theorem travel_checkedLive (base : Address) (v : BitVec 8) (s : Machine) :
    Travel s (checkedLive base v s) := by
  unfold checkedLive
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_localIdentity (base word : Address) (s : Machine) :
    Travel s (localIdentityState base word s) := by
  unfold localIdentityState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_mismatch (base pos endAt : Address) (s : Machine) :
    Travel s (mismatchState base pos endAt s) := by
  unfold mismatchState
  exact (Travel.branch _ _)

theorem travel_memberAddress (base v26 v21 : Address) (s : Machine) :
    Travel s (memberAddressState base v26 v21 s) := by
  unfold memberAddressState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))))

theorem travel_addedMember (base v21 : Address) (s : Machine) :
    Travel s (addedMemberState base v21 s) := by
  unfold addedMemberState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_stepped (base slot n : Address) (s : Machine) :
    Travel s (stepped base slot n s) := by
  unfold stepped
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _)))

theorem travel_endMembers (base : Address) (s : Machine) :
    Travel s (endMembersState base s) := by
  unfold endMembersState
  exact (Travel.branch _ _)

end Discv5.OnFindNode.RISCV64
