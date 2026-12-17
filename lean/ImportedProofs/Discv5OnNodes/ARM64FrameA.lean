import ImportedProofs.Discv5OnNodes.ARM64Travel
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

theorem travel_knownTotal (base : Address) (answer : BitVec 8) (s : State) :
    Travel s (knownTotalState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_increment (base : Address) (v : BitVec 8) (s : State) :
    Travel s (increment base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_retain (base a : Address) (s : State) :
    Travel s (retainState base a s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_cap (base a b : Address) (s : State) :
    Travel s (capState base a b s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_floorOne (base a : Address) (s : State) :
    Travel s (floorOneState base a s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_needMore (base a b : Address) (s : State) :
    Travel s (needMoreState base a b s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_table (base root : Address) (s : State) :
    Travel s (table base root s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_scaled (base : Address) (j : Fin 4) (s : State) :
    Travel s (scaled base j s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_item_uintResult (base answer : Address) (s : State) :
    Travel s (item_uintResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.ARM64
