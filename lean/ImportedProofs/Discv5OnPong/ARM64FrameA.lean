import ImportedProofs.Discv5OnPong.ARM64Travel
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

theorem travel_request_matchResult (base answer : Address) (s : State) :
    Travel s (request_matchResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_msg_field_4Result (base answer : Address) (s : State) :
    Travel s (msg_field_4ResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_item_uint_6Result (base answer : Address) (s : State) :
    Travel s (item_uint_6ResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_actionResult (base answer : Address) (s : State) :
    Travel s (actionResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_node_findResult (base answer : Address) (s : State) :
    Travel s (node_findResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_idSize (base pos : Address) (s : State) :
    Travel s (idSizeState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_kind (base pos : Address) (s : State) :
    Travel s (kindState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readSize (base word : Address) (s : State) :
    Travel s (readSizeState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnPong.ARM64
