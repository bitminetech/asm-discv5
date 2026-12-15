import Proofs.Discv5ShellReceiveMacOSX86FreeCloseStage
import Proofs.Discv5ShellReceiveMacOSX86Callback
import Proofs.Discv5ShellReceiveMacOSX86LocalFreeStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.Bucket.X86_64 (writeN_outside)
variable {m : Mem} {q : Queue} {old : CancelState} {bitmap : Val} {anchor : Cpu}

/-- The callback may run at a different stack depth. The loader frame
uses the callback stack while preserving the original code and stop PCs. -/
structure CallbackLoad (watch : Val → Prop) (s anchor u : Cpu) (exports : String → Val) (p : ProcessView)
    (l : Loader) : Prop where
  base : anchor.rip = s.rip
  stop : continuation anchor = continuation s
  stack : u.regs.rsp = sp anchor-8
  current : LoadedAt anchor u exports l
  area : LoadArea watch anchor p
  parcel : ParcelReads watch anchor u
  room : NestedArea anchor

def callbackChecks (anchor u : Cpu) (p : ProcessView) (q : Queue) (bitmap : Val)
    (free : Cleanup.FreeABI) (abi : ReleaseABI) :=
  let close := closeCheck anchor p q.fd.toUInt32 (continuation u) abi.close abi.result
  if bitmap = 0 then [close] else [freeCheck anchor p bitmap free,close]

theorem Dispatch.loaded (d : Dispatch s exports p m u) (h : Held s p old q bitmap m)
    (a : Layout s p) (targets : CleanupTargets s) (loc : Location s p q)
    (load : CallbackLoad watch s anchor u exports p l) (free : Cleanup.FreeABI) (abi : ReleaseABI) :
    ∃ tr v k, CallbackRun s exports p u q bitmap free abi tr v ∧ tr.length ≤ 11 ∧
      CallbackExit s p u v q ∧
      Stage watch anchor exports u v l k 21 (callbackChecks anchor u p q bitmap free abi) := by
  obtain ⟨point,arg,ptr,fd⟩ := d.enter h loc
  have code : Cleanup.Code anchor.rip (continuation anchor) := by
    rw [load.base,load.stop]; exact ⟨a.outside,targets.close,a.target⟩
  rw [← load.base] at point
  by_cases empty : bitmap = 0
  · obtain ⟨tr,v,run,n,back,mem,stage⟩ :=
      direct_stage point code (ptr.trans empty) fd p abi.close abi.result
        load.parcel load.stack load.current load.area
    rw [load.base,load.stop] at run
    refine ⟨tr,v,l.advance anchor exports Cleanup.closeImage,⟨arg,fd,by rw [if_pos empty];exact ⟨run,n⟩⟩,by omega,d.finish h back ?_,?_⟩
    · rw [mem]
      exact fun z outside =>
        writeN_outside u.mem _ z (abi.result.errno.toBitVec.zeroExtend 64) 4 outside.tls
    · rw [callbackChecks,if_pos empty]
      exact stage.widen (by decide)
  · have space := d.scratch
    rw [← load.base] at space
    obtain ⟨tr,v,run,n,back,writes,stage⟩ :=
      Cleanup.free_close_stage point code space ptr empty fd free abi.close abi.result
        load.parcel load.stack load.current load.area load.room
    rw [load.base,load.stop] at run
    refine ⟨tr,v,(l.nested anchor exports Cleanup.freeImage).advance anchor exports Cleanup.closeImage,
      ⟨arg,fd,by rw [if_neg empty];exact ⟨run,n⟩⟩,by omega,d.finish h back writes,?_⟩
    rw [callbackChecks,if_neg empty]
    exact stage

end Timer

end Discv5.ShellReceive.MacOS.X86_64
