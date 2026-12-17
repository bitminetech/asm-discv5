import ImportedProofs.Discv5OnNodes.X86_64FrameA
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

theorem travel_msg_field_2Result (base answer : Address) (s : Cpu) :
    Travel s (msg_field_2ResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_request_matchResult (base answer : Address) (s : Cpu) :
    Travel s (request_matchResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_idSize (base flag : Address) (s : Cpu) :
    Travel s (idSizeState base flag s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_kind (base flag : Address) (s : Cpu) :
    Travel s (kindState base flag s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_forLookup (base : Address) (v : BitVec 8) (s : Cpu) :
    Travel s (forLookupState base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_items (base pos endAt : Address) (s : Cpu) :
    Travel s (itemsState base pos endAt s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_selectRequest (base : Address) (s : Cpu) :
    Travel s (selectRequestState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_makeHeader (base : Address) (s : Cpu) :
    Travel s (makeHeaderState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readOffset (base word : Address) (s : Cpu) :
    Travel s (readOffsetState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.X86_64
