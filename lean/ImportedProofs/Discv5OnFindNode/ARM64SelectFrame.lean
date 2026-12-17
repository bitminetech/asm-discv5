import ImportedProofs.Discv5OnFindNode.ARM64Travel
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem travel_beginSelect (base : Address) (s : State) :
    Travel s (beginSelectState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_results (base pos endAt : Address) (s : State) :
    Travel s (resultsState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_resultRoom (base pos : Address) (s : State) :
    Travel s (resultRoomState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_nextDistance (base word : Address) (s : State) :
    Travel s (nextDistanceState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_remoteNode (base answer : Address) (s : State) :
    Travel s (remoteNodeState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_selfAddress (base : Address) (s : State) :
    Travel s (selfAddressState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_addedSelf (base : Address) (s : State) :
    Travel s (addedSelfState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnFindNode.ARM64
