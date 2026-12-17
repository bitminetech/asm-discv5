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

theorem travel_beginSelect (base : Address) (s : Cpu) :
    Travel s (beginSelectState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_results (base pos endAt : Address) (s : Cpu) :
    Travel s (resultsState base pos endAt s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_resultRoom (base pos : Address) (s : Cpu) :
    Travel s (resultRoomState base pos s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_nextDistance (base word : Address) (s : Cpu) :
    Travel s (nextDistanceState base word s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_remoteNode (base answer : Address) (s : Cpu) :
    Travel s (remoteNodeState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_addedSelf (base : Address) (s : Cpu) :
    Travel s (addedSelfState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

end Discv5.OnFindNode.X86_64
