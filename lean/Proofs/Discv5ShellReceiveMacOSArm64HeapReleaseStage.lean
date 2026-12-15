import Proofs.Discv5ShellReceiveMacOSArm64LocalFreeStage
import Proofs.Discv5ShellReceiveMacOSArm64ReleaseStage
import Proofs.Discv5ShellReceiveMacOSArm64HeapRelease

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


open Cleanup (FreeABI closeWrites)
variable {old : CancelState} {q : Queue} {p : Address}

noncomputable def Loader.heapReleased (l : Loader) (c : Context) :=
  ((l.advance c releaseGuard.site.image).nested c Cleanup.freeSite.image).detached c

def heapReleaseChecks (c : Context) (old : CancelState) (q : Queue) (p : Address)
    (free : FreeABI) (abi : ReleaseABI) :=
  maskCheck c 147 old abi.guard :: freeCheck c p free :: detachChecks c old q abi

theorem heap_release_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : HeapSpace c s.mem old q p) (free : FreeABI) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c)
    (room : NestedArea c) (write : NestedWrite c s.mem) :
    ∃ tr t, HeapRelease c s old q p free abi tr t ∧ tr.length = 32 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ SavedFrame s t ∧ Kept s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Changes (closeWrites c c.sp) (unlinked c s.mem) t.mem ∧
      Stage watch c s t l (l.heapReleased c) 64 (heapReleaseChecks c old q p free abi) := by
  obtain ⟨front,v,run,n,active,site,f,count,err,first⟩ := mask_stage releaseGuard h pc old abi.guard current area
  obtain ⟨path,k,pop,awake,atCall,arg,args,ready,code,writes⟩ :=
    unlink_run active site (by rw [f.memory]; exact space.pop)
  rw [f.memory] at writes
  obtain ⟨buf,fd,oldHead⟩ := space.unlink
  rw [← writes] at buf fd oldHead
  have lead := unlink_stage active site (by rw [f.memory]; exact space.pop) first.loaded area handler
  obtain ⟨tail,w,body,j,ok,restorePC,kept,flags,value,changes,release⟩ :=
    local_free_stage a awake atCall arg buf free abi.close abi.result lead.loaded area room
      (by rw [writes];exact write.keep (unlink_effect c s.mem))
  rw [fd] at release
  rw [writes] at changes
  have mode := heap_mode a space (t := w) changes
  obtain ⟨last,t,back,l,act,dest,frame,final,error,lastStage⟩ :=
    restore_stage ok mode restorePC abi.restore release.loaded area
  have delta : Changes (closeWrites c c.sp) (unlinked c s.mem) t.mem := by rw [frame.memory]; exact changes
  refine ⟨_,t,⟨front,v,path,tail,w,last,rfl,run,pop,oldHead,fd,body,back⟩,?_,act,dest,
    heap_saved a h act space delta,((f.args.trans args).trans kept).trans frame.args,
    final.trans (flags.trans (ready.trans count)),error.trans (value.trans (code.trans err)),delta,
    ((first.append lead).append release).append lastStage⟩
  simp [n,k,j,l]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
