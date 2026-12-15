import Proofs.Discv5ShellReceiveMacOSArm64BitmapArea

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

theorem got_set_stage (point : WritePoint c s 97)
    (space : SetSpace c s.mem p x y) (socket : socketFD c s = x) (queue : queueFD c s = y)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (abi : SetABI) (current : LoadedAt c s l)
    (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ trace v, AllocateRun c s old abi (allocated c s p) trace v ∧ trace.length = 18 ∧
      WritePoint c v 109 ∧ Kept s v ∧ v.mem = fill s.mem p (bitmapBytes x y) ∧
      v.readReg64 .x0 = p ∧ v.readReg32 (.gpr 24) = highFD x y ∧
      v.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ v.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s v l (l.allocating c) 34 (setAllocationChecks c old abi p x y) := by
  have h := point.active
  have count : countWords c s = selectWords x.toNat y.toNat := by rw [countWords,socket,queue]
  have zero : (allocated c s p).memory = fill s.mem p (bitmapBytes x y) := by
    rw [← socket,← queue]; rfl
  have loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event (allocated c s p).memory := by
    rw [zero]
    apply h.loans.bytes
    rw [List.length_replicate]; exact space.span
  have change : Changes (setWrites c p x y) s.mem (allocated c s p).memory := by
    rw [zero];exact bitmap_change c (zero_changes ..)
  obtain ⟨front,v,path,n,live,site,kept,mem,val,high,ready,err,stage⟩ :=
    allocate_stage h point.pc first second old abi (allocated c s p) loans current area heap.keep change
      (fun dest reply => reply = allocateSetReturn c.process dest.mem (some p) (bitmapBytes x y) 0)
      (by
        intro writes supported dest eq
        rw [eq,allocated,count]
        exact set_allocation_overlay heap supported _)
  rw [socket,queue] at high
  rw [count] at stage
  rw [if_neg (show (allocated c s p).value ≠ 0 from space.nonnull)] at site
  exact ⟨front,v,path,n,⟨live,site,by rw [mem];exact (change.writable _ _).trans point.write⟩,
    kept,mem.trans zero,val,high,ready,err,stage⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
