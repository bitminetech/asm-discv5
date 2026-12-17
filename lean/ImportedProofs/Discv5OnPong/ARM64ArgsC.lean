import ImportedProofs.Discv5OnPong.ARM64PassC
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem copyId_args (w : Inv l i d code initial .copyId s) :
    CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 (copy_9Call initial.pc s) := by
  obtain ⟨h,selected,seq,req,loc,len,slotReg,filled⟩ := w
  refine ⟨?_,?_,rfl⟩
  · change s.readReg64 (.gpr 22) + 48#64 = _
    rw [slotReg]; rfl
  · change s.readReg64 (.gpr 28) + 176#64 = _
    rw [h.work]; rfl

theorem retire_args (w : Inv l i d code initial .retire s) :
    EndArgs l (indexOf i) (request_endCall initial.pc s) := by
  obtain ⟨h,selected,seq,req,published⟩ := w
  exact ⟨h.work,req,rfl⟩

theorem find_args (w : Inv l i d code initial .find s) :
    FindArgs l (indexOf i) (node_findCall initial.pc s) := by
  obtain ⟨h,selected,seq,closed,req⟩ := w
  exact ⟨h.work,req⟩

theorem request_args (w : Inv l i d code initial .request s) :
    RefreshArgs l (peerOf i) (request_startCall initial.pc s) := by
  obtain ⟨h,selected,closed,update,peer⟩ := w
  exact ⟨h.work,peer,rfl,rfl,rfl⟩

end Discv5.OnPong.ARM64
