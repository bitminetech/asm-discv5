import ImportedProofs.Discv5OnNodes.ARM64FrameA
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

theorem travel_msg_field_2Result (base answer : Address) (s : State) :
    Travel s (msg_field_2ResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_request_matchResult (base answer : Address) (s : State) :
    Travel s (request_matchResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_idSize (base pos : Address) (s : State) :
    Travel s (idSizeState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_kind (base pos : Address) (s : State) :
    Travel s (kindState base pos s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_forLookup (base : Address) (v : BitVec 8) (s : State) :
    Travel s (forLookupState base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_items (base pos endAt : Address) (s : State) :
    Travel s (itemsState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readSize (base word : Address) (s : State) :
    Travel s (readSizeState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_takeTotal (base : Address) (s : State) :
    Travel s (takeTotalState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readKind (base word : Address) (s : State) :
    Travel s (readKindState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.ARM64
