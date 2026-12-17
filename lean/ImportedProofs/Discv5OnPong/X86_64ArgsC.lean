import ImportedProofs.Discv5OnPong.X86_64PassC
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

theorem copyId_args (w : Inv l i d code initial .copyId s) :
    CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 (copy_9Call initial.rip s) := by
  obtain ⟨h,selected,seq,req,loc,len,slotReg,filled⟩ := w
  refine ⟨?_,?_,rfl⟩
  · change s.regs.r12 + 48#64 = _
    rw [slotReg]; rfl
  · change s.regs.r15 + 176#64 = _
    rw [h.work]; rfl

theorem retire_args (w : Inv l i d code initial .retire s) :
    EndArgs l (indexOf i) (request_endCall initial.rip s) := by
  obtain ⟨h,selected,seq,req,published⟩ := w
  exact ⟨h.work,req,rfl⟩

theorem find_args (w : Inv l i d code initial .find s) :
    FindArgs l (indexOf i) (node_findCall initial.rip s) := by
  obtain ⟨h,selected,seq,closed,req⟩ := w
  exact ⟨h.work,req⟩

theorem request_args (w : Inv l i d code initial .request s) :
    RefreshArgs l (peerOf i) (request_startCall initial.rip s) := by
  obtain ⟨h,selected,closed,update,peer⟩ := w
  exact ⟨h.work,peer,rfl,rfl,rfl⟩

end Discv5.OnPong.X86_64
