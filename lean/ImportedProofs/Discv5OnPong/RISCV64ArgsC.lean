import ImportedProofs.Discv5OnPong.RISCV64PassC
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem copyId_args :
    CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 (copy_9Call s base (slot l d).base l.scratch.base) := by
  have dest : (copy_9Call s base (slot l d).base l.scratch.base).regs.get? .x10 = some (baseAt l d 48) := by simp (disch := decide) only [copy_9Call,called,advanceData,read_put_other,read_put]; rfl
  have source : (copy_9Call s base (slot l d).base l.scratch.base).regs.get? .x11 = some (l.scratch.base+176) := by simp (disch := decide) only [copy_9Call,called,advanceData,read_put_other,read_put]; rfl
  have amount : (copy_9Call s base (slot l d).base l.scratch.base).regs.get? .x12 = some 32 := by simp (disch := decide) only [copy_9Call,called,advanceData,read_put_other,read_put]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Copy.RISCV64.pointer,dest]; rfl
  · rw [Copy.RISCV64.sourcePointer,source]; rfl
  · rw [Copy.RISCV64.count,amount]; rfl
  · rw [Copy.RISCV64.pointer,dest]; rfl
  · rw [Copy.RISCV64.sourcePointer,source]; rfl
  · rw [Copy.RISCV64.count,amount]; rfl

theorem retire_args :
    EndArgs l (indexOf i) (request_endCall s base l.scratch.base (record l (indexOf i)).base) := by
  constructor <;> simp (disch := decide) only [request_endCall,called,advanceData,read_put_other,read_put]
  rfl

theorem find_args :
    FindArgs l (indexOf i) (node_findCall s base l.scratch.base (record l (indexOf i)).base) := by
  constructor <;> simp (disch := decide) only [node_findCall,called,advanceData,read_put_other,read_put]

theorem request_args :
    RefreshArgs l (peerOf i) (request_startCall s base l.scratch.base (member l (peerOf i))) := by
  constructor <;> simp (disch := decide) only [request_startCall,called,advanceData,read_put_other,read_put] <;> rfl

end Discv5.OnPong.RISCV64
