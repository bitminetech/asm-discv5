import Proofs.Discv5ShellReceiveMacOSArm64IdleStage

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


open Discv5.ShellReceive (Event)
variable {old : CancelState} {q : Queue} {origin due : Nat}

theorem release_idle_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : ReleaseSpace c s.mem old q) (abi : ReleaseABI)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (noneReady : s.readReg64 (.gpr 22) = 0)
    (code : UInt64) (err : s.readReg64 (.gpr 23) = code.toBitVec)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c) :
    ∃ trace out, ReleaseIdle c s old q abi trace out ∧ trace.length = 39 ∧
      Reloaded s out ∧ out.mem = idleBytes (released c s.mem abi.result) c.event code.toBitVec ∧
      EventImage out.mem c.event (.idle code) ∧
      Stage watch c s out l (l.released c) 63 (releaseChecks c old q abi) := by
  obtain ⟨front,v,path,n,act,site,saved,_,count,error,mem,_,first⟩ :=
    release_stage a h pc space abi current area handler
  have zero : v.readReg .W32 (.gpr 22) = 0 := by
    change pollWord (v.readReg64 (.gpr 22)) = _
    rw [count,noneReady]; rfl
  obtain ⟨tail,out,k,run,rest,bytes,event,last⟩ :=
    idle_exit_stage act site zero safe code (error.trans err) first.loaded area output
  rw [mem] at bytes
  exact ⟨_,out,⟨front,v,tail,rfl,path,run⟩,by simp [n,k],saved.reload rest,bytes,event,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
