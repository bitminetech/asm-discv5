import ImportedProofs.Discv5OnNodes.X86_64FrameB
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

theorem travel_origin (base : Address) (s : Cpu) :
    Travel s (originState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_listPointer (base word : Address) (s : Cpu) :
    Travel s (listPointerState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readSpan (base word : Address) (s : Cpu) :
    Travel s (readSpanState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_getLimit (base : Address) (s : Cpu) :
    Travel s (getLimitState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_getChild (base : Address) (s : Cpu) :
    Travel s (getChildState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_childSpan (base word : Address) (s : Cpu) :
    Travel s (childSpanState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_repeatChild (base : Address) (s : Cpu) :
    Travel s (repeatChildState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_takeTotalBack (base word : Address) (s : Cpu) :
    Travel s (takeTotalBackState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_five (base : Address) (s : Cpu) :
    Travel s (fiveState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.X86_64
