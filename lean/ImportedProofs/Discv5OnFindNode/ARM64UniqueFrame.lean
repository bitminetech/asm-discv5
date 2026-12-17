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

theorem travel_item_uintResult (base answer : Address) (s : State) :
    Travel s (item_uintResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_takeValue (base : Address) (s : State) :
    Travel s (takeValueState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_tooFar (base pos : Address) (s : State) :
    Travel s (tooFarState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_distanceRoom (base pos : Address) (s : State) :
    Travel s (distanceRoomState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_beginUnique (base : Address) (s : State) :
    Travel s (beginUniqueState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_duplicateEnd (base pos endAt : Address) (s : State) :
    Travel s (duplicateEndState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_priorDistance (base word : Address) (s : State) :
    Travel s (priorDistanceState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_duplicate (base pos endAt : Address) (s : State) :
    Travel s (duplicateState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_skipPrior (base : Address) (s : State) :
    Travel s (skipPriorState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_addedDistance (base : Address) (s : State) :
    Travel s (addedDistanceState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnFindNode.ARM64
