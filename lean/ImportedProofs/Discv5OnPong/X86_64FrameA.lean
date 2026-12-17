import ImportedProofs.Discv5OnPong.X86_64Travel
namespace Discv5.OnPong.X86_64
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

theorem travel_item_uintResult (base answer : Address) (s : Cpu) :
    Travel s (item_uintResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_request_matchResult (base answer : Address) (s : Cpu) :
    Travel s (request_matchResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_msg_field_4Result (base answer : Address) (s : Cpu) :
    Travel s (msg_field_4ResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_item_uint_6Result (base answer : Address) (s : Cpu) :
    Travel s (item_uint_6ResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_actionResult (base answer : Address) (s : Cpu) :
    Travel s (actionResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_node_findResult (base answer : Address) (s : Cpu) :
    Travel s (node_findResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_idSize (base flag : Address) (s : Cpu) :
    Travel s (idSizeState base flag s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_kind (base flag : Address) (s : Cpu) :
    Travel s (kindState base flag s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_takeSeq (base : Address) (s : Cpu) :
    Travel s (takeSeqState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

end Discv5.OnPong.X86_64
