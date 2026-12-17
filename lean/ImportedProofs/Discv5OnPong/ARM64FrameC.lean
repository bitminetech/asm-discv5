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

theorem travel_ipOrigin (base : Address) (s : State) :
    Travel s (ipOriginState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_selectPeer (base word : Address) (s : State) :
    Travel s (selectPeerState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_ipv4 (base pos : Address) (s : State) :
    Travel s (ipv4State base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_ipv6 (base pos : Address) (s : State) :
    Travel s (ipv6State base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_badPort (base pos : Address) (s : State) :
    Travel s (badPortState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_family (base pos : Address) (s : State) :
    Travel s (familyState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_stale (base pos endAt : Address) (s : State) :
    Travel s (staleState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnPong.ARM64
