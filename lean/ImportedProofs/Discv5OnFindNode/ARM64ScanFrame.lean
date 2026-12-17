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

theorem travel_beginMembers (base word : Address) (s : State) :
    Travel s (beginMembersState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_slotRoom (base pos : Address) (s : State) :
    Travel s (slotRoomState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_marked (base : Address) (v : BitVec 8) (s : State) :
    Travel s (marked base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_checkedLive (base : Address) (v : BitVec 8) (s : State) :
    Travel s (checkedLive base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_localIdentity (base word : Address) (s : State) :
    Travel s (localIdentityState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_mismatch (base pos endAt : Address) (s : State) :
    Travel s (mismatchState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_memberAddress (base : Address) (s : State) :
    Travel s (memberAddressState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_addedMember (base : Address) (s : State) :
    Travel s (addedMemberState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_stepped (base n : Address) (s : State) :
    Travel s (stepped base n s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_endMembers (base : Address) (s : State) :
    Travel s (endMembersState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnFindNode.ARM64
