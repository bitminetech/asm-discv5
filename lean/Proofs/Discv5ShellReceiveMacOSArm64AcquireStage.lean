import Proofs.Discv5ShellReceiveMacOSArm64DisableStage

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

def Loader.acquire (l : Loader) (c : Context) :=
  (l.advance c Service.disableAcquire.image).advance c Service.openQueue.image

def queueChecks (c : Context) (old : CancelState) (abi : QueueABI) (out : QueueOutput) :=
  [disableCheck c old abi.disable,queueCheck c out abi.openQueue]

theorem acquire_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp + 224) 4 = true) (old : CancelState) (abi : QueueABI)
    (r : QueueOutput) (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, AcquireRun c s old abi r tr t ∧ tr.length = 11 ∧ Acquired c s t old r ∧
      Stage watch c s t l (l.acquire c) 27 (queueChecks c old abi r) := by
  obtain ⟨front,v,path,m,active,site,kept,tick,mem⟩ := disable a h pc old abi.disable
  obtain ⟨tail,t,run,n,last,dest,args,due,writes,val⟩ := queue_call a active site r abi.openQueue
  have save := path.stage h pc current area
  have opened := QueueRun.stage a run active save.loaded area
  rw [mem] at writes
  refine ⟨_,t,⟨front,v,tail,rfl,path,run⟩,?_,⟨last,dest,queue_saved a h last old r writes,
    kept.trans args,due.trans tick,saved_mode a read old r writes,val,?_,writes⟩,save.append opened⟩
  · simp [m,n]
  · rw [writes,read_errno_write]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
