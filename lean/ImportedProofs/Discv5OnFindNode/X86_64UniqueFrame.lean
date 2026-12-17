import ImportedProofs.Discv5OnFindNode.X86_64Travel
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem travel_item_uintResult (base answer : Address) (s : Cpu) :
    Travel s (item_uintResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_tooFar (base pos : Address) (s : Cpu) :
    Travel s (tooFarState base pos s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_distanceRoom (base pos : Address) (s : Cpu) :
    Travel s (distanceRoomState base pos s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_beginUnique (base : Address) (s : Cpu) :
    Travel s (beginUniqueState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_duplicateEnd (base pos endAt : Address) (s : Cpu) :
    Travel s (duplicateEndState base pos endAt s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_duplicate (base pos endAt : Address) (s : Cpu) :
    Travel s (duplicateState base pos endAt s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_skipPrior (base : Address) (s : Cpu) :
    Travel s (skipPriorState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_addedDistance (base : Address) (s : Cpu) :
    Travel s (addedDistanceState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

end Discv5.OnFindNode.X86_64
