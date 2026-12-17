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

theorem travel_item_uintResult (base answer : Address) (s : Machine) :
    Travel s (item_uintResultState base answer s) := by
  unfold item_uintResultState
  exact (Travel.branch _ _)

theorem travel_takeValue (base v10 : Address) (s : Machine) :
    Travel s (takeValueState base v10 s) := by
  unfold takeValueState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_tooFar (base pos : Address) (s : Machine) :
    Travel s (tooFarState base pos s) := by
  unfold tooFarState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_distanceRoom (base pos : Address) (s : Machine) :
    Travel s (distanceRoomState base pos s) := by
  unfold distanceRoomState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_beginUnique (base v26 : Address) (s : Machine) :
    Travel s (beginUniqueState base v26 s) := by
  unfold beginUniqueState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))))

theorem travel_duplicateEnd (base pos endAt : Address) (s : Machine) :
    Travel s (duplicateEndState base pos endAt s) := by
  unfold duplicateEndState
  exact (Travel.branch _ _)

theorem travel_priorDistance (base v7 v6 word : Address) (s : Machine) :
    Travel s (priorDistanceState base v7 v6 word s) := by
  unfold priorDistanceState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))

theorem travel_duplicate (base pos endAt : Address) (s : Machine) :
    Travel s (duplicateState base pos endAt s) := by
  unfold duplicateState
  exact (Travel.branch _ _)

theorem travel_skipPrior (base v7 : Address) (s : Machine) :
    Travel s (skipPriorState base v7 s) := by
  unfold skipPriorState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_appendAddress (base v20 v6 : Address) (s : Machine) :
    Travel s (appendAddressState base v20 v6 s) := by
  unfold appendAddressState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_addedDistance (base v20 : Address) (s : Machine) :
    Travel s (addedDistanceState base v20 s) := by
  unfold addedDistanceState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

end Discv5.OnFindNode.RISCV64
