import ImportedProofs.Discv5OnNodes.X86_64FrameC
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

theorem travel_one (base : Address) (s : Cpu) :
    Travel s (oneState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_afterEnd (base : Address) (s : Cpu) :
    Travel s (afterEndState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_readNow (base word : Address) (s : Cpu) :
    Travel s (readNowState base word s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_addSecond (base : Address) (s : Cpu) :
    Travel s (addSecondState base s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_which (base : Address) (val : BitVec 8) (s : Cpu) :
    Travel s (whichState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_oldTotal (base : Address) (val : BitVec 8) (s : Cpu) :
    Travel s (oldTotalState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_seen (base : Address) (val : BitVec 8) (s : Cpu) :
    Travel s (seenState base val s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.X86_64
