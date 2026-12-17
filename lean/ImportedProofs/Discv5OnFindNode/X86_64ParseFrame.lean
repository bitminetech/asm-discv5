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

theorem travel_msg_fieldResult (base answer : Address) (s : Cpu) :
    Travel s (msg_fieldResultState base answer s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_kind (base flag : Address) (s : Cpu) :
    Travel s (kindState base flag s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_listOrigin (base word : Address) (s : Cpu) :
    Travel s (listOriginState base word s) := by
  constructor <;> simp only [listOriginState,movePC,addRegister,Regs.set,fixedRegs,Crypto.X86_64.platformState,Flags.add]
  rfl

theorem travel_listBounds (base word : Address) (s : Cpu) :
    Travel s (listBoundsState base word s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_items (base pos endAt : Address) (s : Cpu) :
    Travel s (itemsState base pos endAt s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_itemAddress (base word : Address) (s : Cpu) :
    Travel s (itemAddressState base word s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

end Discv5.OnFindNode.X86_64
