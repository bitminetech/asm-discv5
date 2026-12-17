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

theorem travel_takeSeq (base : Address) (s : State) :
    Travel s (takeSeqState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_takeRequest (base : Address) (s : State) :
    Travel s (takeRequestState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readKind (base word : Address) (s : State) :
    Travel s (readKindState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readSizeIP (base word : Address) (s : State) :
    Travel s (readSizeIPState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_takePort (base : Address) (s : State) :
    Travel s (takePortState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_takeAction (base : Address) (s : State) :
    Travel s (takeActionState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_versions (base : Address) (s : State) :
    Travel s (versionsState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_ipStart (base : Address) (s : State) :
    Travel s (ipStartState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readOffset (base word : Address) (s : State) :
    Travel s (readOffsetState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnPong.ARM64
