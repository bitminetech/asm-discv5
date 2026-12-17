import ImportedProofs.Discv5OnNodes.X86_64Travel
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

theorem travel_increment (base : Address) (v : BitVec 8) (s : Cpu) :
    Travel s (increment base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_testedTotal (base : Address) (v : BitVec 8) (s : Cpu) :
    Travel s (testedTotal base v s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_needMore (base a b : Address) (s : Cpu) :
    Travel s (needMoreState base a b s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_retain (base flag : Address) (s : Cpu) :
    Travel s (retainState base flag s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_cap (base a b : Address) (s : Cpu) :
    Travel s (capState base a b s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_floorOne (base a : Address) (s : Cpu) :
    Travel s (floorOneState base a s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_table (base root : Address) (s : Cpu) :
    Travel s (table base root s) := by
  have left (s : Cpu) (v pc : Address) : Travel s (movePC s .rcx v pc) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  have right (s : Cpu) (v pc : Address) : Travel s (movePC s .rax v pc) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact (left s _ _).trans (right _ _ _)
theorem travel_scaled (base : Address) (j : Fin 4) (s : Cpu) :
    Travel s (scaled base j s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem travel_item_uintResult (base answer : Address) (s : Cpu) :
    Travel s (item_uintResultState base answer s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.OnNodes.X86_64
