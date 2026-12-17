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

theorem travel_beginSelect (base : Address) (s : Machine) :
    Travel s (beginSelectState base s) := by
  unfold beginSelectState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_results (base pos endAt : Address) (s : Machine) :
    Travel s (resultsState base pos endAt s) := by
  unfold resultsState
  exact (Travel.branch _ _)

theorem travel_resultRoom (base pos : Address) (s : Machine) :
    Travel s (resultRoomState base pos s) := by
  unfold resultRoomState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_nextDistance (base v26 v25 word : Address) (s : Machine) :
    Travel s (nextDistanceState base v26 v25 word s) := by
  unfold nextDistanceState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))))))

theorem travel_remoteNode (base answer : Address) (s : Machine) :
    Travel s (remoteNodeState base answer s) := by
  unfold remoteNodeState
  exact (Travel.branch _ _)

theorem travel_selfAddress (base v26 v21 : Address) (s : Machine) :
    Travel s (selfAddressState base v26 v21 s) := by
  unfold selfAddressState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide))))))

theorem travel_addedSelf (base v21 : Address) (s : Machine) :
    Travel s (addedSelfState base v21 s) := by
  unfold addedSelfState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

end Discv5.OnFindNode.RISCV64
