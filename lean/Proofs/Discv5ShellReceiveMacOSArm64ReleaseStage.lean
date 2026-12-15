import Proofs.Discv5ShellReceiveMacOSArm64DirectStage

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


variable {old : CancelState} {q : Queue}

def Loader.detached (l : Loader) (c : Context) :=
  (l.advance c Cleanup.closeImage).advance c Service.restore.image

def Loader.released (l : Loader) (c : Context) :=
  (l.advance c releaseGuard.site.image).detached c

def detachChecks (c : Context) (old : CancelState) (q : Queue) (abi : ReleaseABI) :=
  [closeCheck c (UInt32.ofBitVec (q.fd.toBitVec.truncate 32)) (sitePC c.base 155) abi.close abi.result,
   restoreCheck c old abi.restore]

def releaseChecks (c : Context) (old : CancelState) (q : Queue) (abi : ReleaseABI) :=
  maskCheck c 147 old abi.guard :: detachChecks c old q abi

theorem release_disabled_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 150)
    (space : ReleaseSpace c s.mem old q) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) :
    ∃ tr t, DisabledRelease c s old q abi tr t ∧ tr.length = 19 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ SavedFrame s t ∧ Kept s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.mem = released c s.mem abi.result ∧
      t.mem.read64 (c.process.thread+8) = q.previousHandler.toBitVec ∧
      Stage watch c s t l (l.detached c) 35 (detachChecks c old q abi) := by
  obtain ⟨path,k,pop,awake,atCall,arg,args,ready,code,writes⟩ :=
    unlink_run h pc space.pop
  obtain ⟨buf,fd,oldHead⟩ := space.unlinked
  rw [← writes] at buf fd oldHead
  have first := unlink_stage h pc space.pop current area handler
  obtain ⟨tail,w,body,m,ok,restorePC,kept,ready',code',mem,second⟩ :=
    close_direct_stage a awake atCall arg buf abi.close abi.result first.loaded area
  rw [fd] at second
  rw [writes] at mem
  have mode := released_mode a space abi.result (t := w) mem
  obtain ⟨final,t,back,l,act,dest,frame,flags,error,last⟩ :=
    restore_stage ok mode restorePC abi.restore second.loaded area
  have result : t.mem = released c s.mem abi.result := frame.memory.trans mem
  refine ⟨_,t,⟨path,tail,final,w,rfl,pop,oldHead,fd,body,back⟩,?_,act,dest,
    released_saved a h act space abi.result result,(args.trans kept).trans frame.args,
    flags.trans (ready'.trans ready),error.trans (code'.trans code),result,?_,(first.append second).append last⟩
  · simp [k,m,l]
  · rw [result]; exact released_head space abi.result

theorem release_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : ReleaseSpace c s.mem old q) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) :
    ∃ tr t, ReleaseRun c s old q abi tr t ∧ tr.length = 25 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ SavedFrame s t ∧ Kept s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.mem = released c s.mem abi.result ∧
      t.mem.read64 (c.process.thread+8) = q.previousHandler.toBitVec ∧
      Stage watch c s t l (l.released c) 49 (releaseChecks c old q abi) := by
  obtain ⟨front,v,run,n,active,site,f,count,err,first⟩ :=
    mask_stage releaseGuard h pc old abi.guard current area
  obtain ⟨tail,t,last,k,act,dest,saved,args,flags,error,mem,head,lastStage⟩ :=
    release_disabled_stage a active site (by rw [f.memory]; exact space) abi first.loaded area handler
  rw [f.memory] at mem
  exact ⟨_,t,⟨front,tail,v,rfl,run,last⟩,by simp [n,k],act,dest,saved_trans f.saved saved,
    f.args.trans args,flags.trans count,error.trans err,mem,head,first.append lastStage⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
