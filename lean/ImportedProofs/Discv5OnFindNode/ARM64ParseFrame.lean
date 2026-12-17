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

theorem travel_msg_fieldResult (base answer : Address) (s : State) :
    Travel s (msg_fieldResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readKind (base word : Address) (s : State) :
    Travel s (readKindState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_kind (base pos : Address) (s : State) :
    Travel s (kindState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_listOrigin (base word : Address) (s : State) :
    Travel s (listOriginState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_listBounds (base word : Address) (s : State) :
    Travel s (listBoundsState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_items (base pos endAt : Address) (s : State) :
    Travel s (itemsState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_itemAddress (base word : Address) (s : State) :
    Travel s (itemAddressState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnFindNode.ARM64
