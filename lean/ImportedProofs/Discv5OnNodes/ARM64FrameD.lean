import ImportedProofs.Discv5OnNodes.ARM64FrameC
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

theorem travel_five (base : Address) (s : State) :
    Travel s (fiveState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_one (base : Address) (s : State) :
    Travel s (oneState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_afterEnd (base : Address) (s : State) :
    Travel s (afterEndState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readNow (base word : Address) (s : State) :
    Travel s (readNowState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_addSecond (base : Address) (s : State) :
    Travel s (addSecondState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_purpose (base : Address) (val : BitVec 8) (s : State) :
    Travel s (purposeState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_which (base : Address) (val : BitVec 8) (s : State) :
    Travel s (whichState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_oldTotal (base : Address) (val : BitVec 8) (s : State) :
    Travel s (oldTotalState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem travel_seen (base : Address) (val : BitVec 8) (s : State) :
    Travel s (seenState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.ARM64
