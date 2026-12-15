import Proofs.Discv5ShellReceiveMacOSArm64HeapReleaseStage
import Proofs.Discv5ShellReceiveMacOSArm64IdleReleaseStage
import Proofs.Discv5ShellReceiveMacOSArm64HeapIdle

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


variable {old : CancelState} {q : Queue} {p : Address}
open Cleanup (FreeABI)

theorem heap_idle_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : HeapSpace c s.mem old q p) (free : FreeABI) (abi : ReleaseABI)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (zero : s.readReg32 (.gpr 22) = 0)
    (code : UInt64) (err : s.readReg64 (.gpr 23) = code.toBitVec)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c)
    (room : NestedArea c) (write : NestedWrite c s.mem) :
    ∃ tr out, ReleasedIdle c s old q p free abi tr out ∧ tr.length = 46 ∧
      Reloaded s out ∧ EventImage out.mem c.event (.idle code) ∧
      Stage watch c s out l (l.heapReleased c) 78 (heapReleaseChecks c old q p free abi) := by
  obtain ⟨front,v,path,n,act,site,saved,_,count,error,_,first⟩ :=
    heap_release_stage a h pc space free abi current area handler room write
  have low : v.readReg .W32 (.gpr 22) = 0 := by
    change ((v.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 = _
    rw [count,show (s.readReg64 (.gpr 22)).truncate 32 = 0 from zero];rfl
  obtain ⟨tail,out,k,run,rest,_,event,last⟩ :=
    idle_exit_stage act site low safe code (error.trans err) first.loaded area output
  exact ⟨_,out,⟨front,v,tail,rfl,path,run⟩,by simp [n,k],saved.reload rest,event,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
