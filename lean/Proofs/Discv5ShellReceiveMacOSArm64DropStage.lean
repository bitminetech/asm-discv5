import Proofs.Discv5ShellReceiveMacOSArm64AllocateStage
import Proofs.Discv5ShellReceiveMacOSArm64SelectError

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

theorem drop_disabled_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 140)
    (space : ReleaseSpace c s.mem old q) (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 22) = 0) (err : UInt32) (value : s.mem.read32 c.process.errnoAddress = err.toBitVec)
    (get : ABICompletion) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c) :
    ∃ trace out, DropDisabled c s old q get abi trace out ∧ trace.length = 40 ∧
      Reloaded s out ∧ EventImage out.mem c.event (nativeIdle err) ∧
      Stage watch c s out l ((l.advance c Service.allocationErrno.image).detached c) 64
        ([lookupCheck c 140 get] ++ detachChecks c old q abi) := by
  obtain ⟨front,v,call,n,act,site,f,flags,code,first⟩ :=
    lookup_stage Service.allocationErrno loads_alloc h pc get current area
  have branchPC : v.pc = sitePC c.base 143 := site
  have skip := act.step branchPC (.b 28) (by decide) (by decide +kernel)
  let w := v.setPC (v.pc+28)
  have g : Frame v w := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have nextPC : w.pc = sitePC c.base 150 := by
    change v.pc+28 = _
    rw [branchPC]; simp [sitePC,BitVec.add_assoc]
  have jump := Stage.silent skip first.loaded area g.memory rfl (by
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩)
  obtain ⟨release,u,run,k,live,atExit,saved,_,count,error,_,_,second⟩ :=
    release_disabled_stage a (act.keep g act.live) nextPC (by rw [g.memory,f.memory];exact space) abi
      jump.loaded area handler
  have low : u.readReg .W32 (.gpr 22) = 0 := by
    change pollWord (u.readReg64 (.gpr 22)) = _
    rw [count,show w.readReg64 (.gpr 22) = _ from flags,clear]; rfl
  have result : u.readReg64 (.gpr 23) = (UInt64.ofNat err.toNat).toBitVec := by
    rw [error,show w.readReg64 (.gpr 23) = _ from code,value]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,out,m,path,restored,_,image,last⟩ :=
    idle_exit_stage live atExit low safe _ result second.loaded area output
  exact ⟨_,out,⟨front,v,w,release,u,tail,rfl,call,skip,run,path⟩,by simp [n,k,m],
    (saved_trans (f.trans g).saved saved).reload restored,image,((first.append jump).append second).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
