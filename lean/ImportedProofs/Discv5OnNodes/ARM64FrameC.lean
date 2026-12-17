import ImportedProofs.Discv5OnNodes.ARM64FrameB
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

theorem travel_selectRequest (base : Address) (s : State) :
    Travel s (selectRequestState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_activeLookup (base word : Address) (s : State) :
    Travel s (activeLookupState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_makeHeader (base : Address) (s : State) :
    Travel s (makeHeaderState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readOffset (base word : Address) (s : State) :
    Travel s (readOffsetState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_origin (base : Address) (s : State) :
    Travel s (originState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readSpan (base word : Address) (s : State) :
    Travel s (readSpanState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_getLimit (base : Address) (s : State) :
    Travel s (getLimitState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_childSpan (base word : Address) (s : State) :
    Travel s (childSpanState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_repeatChild (base : Address) (s : State) :
    Travel s (repeatChildState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.ARM64
