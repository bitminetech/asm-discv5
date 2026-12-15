import Proofs.Discv5ShellReceiveMacOSArm64IdleResultStage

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

variable {errno : UInt32}

def Loader.afterFailure (l : Loader) (c : Context) (reg : Registration origin due) :=
  match reg with
  | .systemError .. => (l.advance c Service.timerErrno.image).released c
  | _ => l.released c

def failureChecks (c : Context) (old : CancelState) (q : Queue) (reg : Registration origin due)
    (get : ABICompletion) (abi : ReleaseABI) :=
  match reg with
  | .systemError .. => lookupCheck c 144 get :: releaseChecks c old q abi
  | _ => releaseChecks c old q abi

theorem error_exit_stage (a : Area c) (h : Active c s) (space : ReleaseSpace c s.mem old q)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 22) = 0)
    (r : Registration origin due) (failed : Failure r errno) (dest : RegistrationRoute c s r)
    (get : ABICompletion) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c) :
    ∃ tr out, FailureRun c s old q get abi tr out ∧ tr.length ≤ 45 ∧ Reloaded s out ∧
      out.mem = idleBytes (released c s.mem abi.result) c.event (UInt64.ofNat errno.toNat).toBitVec ∧
      EventImage out.mem c.event (nativeIdle errno) ∧
      Stage watch c s out l (l.afterFailure c r) 77 (failureChecks c old q r get abi) := by
  have val : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  cases failed with
  | syscall err _ =>
    obtain ⟨front,v,call,k,act,site,f,flags,code,first⟩ :=
      lookup_stage Service.timerErrno loads_timed h dest.1 get current area
    rw [dest.2,val] at code
    obtain ⟨tail,out,run,n,restored,writes,event,last⟩ :=
      release_idle_stage a act site (by rw [f.memory];exact space) abi safe (flags.trans clear) _ code
        first.loaded area handler output
    rw [f.memory] at writes
    exact ⟨_,out,.syscall call run,by simp [n,k],f.saved.reload restored,writes,event,first.append last⟩
  | receipt err _ =>
    obtain ⟨tail,out,run,n,restored,writes,event,last⟩ :=
      release_idle_stage a h dest.1 space abi safe clear _ (dest.2.trans val) current area handler output
    exact ⟨_,out,.receipt run,by omega,restored,writes,event,last.widen (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
