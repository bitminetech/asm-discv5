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

theorem travel_takeRequest (base : Address) (s : Cpu) :
    Travel s (takeRequestState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_readKind (base : Address) (s : Cpu) :
    Travel s (readKindState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_readSizeIP (base word : Address) (s : Cpu) :
    Travel s (readSizeIPState base word s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_takeAction (base word : Address) (s : Cpu) :
    Travel s (takeActionState base word s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_versions (base : Address) (s : Cpu) :
    Travel s (versionsState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_selectPeer (base : Address) (s : Cpu) :
    Travel s (selectPeerState base s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_ipv4 (base pos : Address) (s : Cpu) :
    Travel s (ipv4State base pos s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_ipv6 (base pos : Address) (s : Cpu) :
    Travel s (ipv6State base pos s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

theorem travel_badPort (base pos : Address) (s : Cpu) :
    Travel s (badPortState base pos s) := by
  exact ⟨Eq.refl s.regs.rsp,Eq.refl s.regs.r15,Eq.refl (fixedRegs s),Eq.refl s.ms,Eq.refl s.mem⟩

end Discv5.OnPong.X86_64
