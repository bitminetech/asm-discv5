import Proofs.Discv5ShellReceiveMacOSArm64IdleReleaseStage
import Proofs.Discv5ShellReceiveMacOSArm64PairIdle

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


def Loader.afterIdlePair (l : Loader) (c : Context) (p : PairPollResult due origin) : Loader :=
  match p with
  | .error .. => (l.advance c Service.timerErrno.image).released c
  | _ => l.released c

def idlePairChecks (c : Context) (old : CancelState) (q : Queue)
    (p : PairPollResult due origin) (get : ABICompletion) (abi : ReleaseABI) :=
  match p with
  | .error .. => lookupCheck c 144 get :: releaseChecks c old q abi
  | _ => releaseChecks c old q abi

theorem pair_idle_stage (a : Area c) (h : Active c s) (space : ReleaseSpace c s.mem old q)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 23) = 0)
    {p : PairPollResult due origin} {event : Event} (result : IdleResult p event)
    (route : PairRoute c s p) (get : ABICompletion) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c) :
    ∃ tr out, PairIdle c s old q get abi tr out ∧ tr.length ≤ 45 ∧ Reloaded s out ∧
      EventImage out.mem c.event event ∧
      Stage watch c s out l (l.afterIdlePair c p) 77 (idlePairChecks c old q p get abi) := by
  cases result with
  | error err valid =>
    have val : err.toBitVec.zeroExtend 64 = (UInt64.ofNat err.toNat).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    obtain ⟨front,v,call,k,act,site,f,flags,code,first⟩ :=
      lookup_stage Service.timerErrno loads_timed h route.1 get current area
    rw [route.2.2,val] at code
    obtain ⟨tail,out,run,n,restored,_,event,last⟩ :=
      release_idle_stage a act site (by rw [f.memory];exact space) abi safe (flags.trans route.2.1) _ code
        first.loaded area handler output
    exact ⟨_,out,.failed call run,by simp [n,k],f.saved.reload restored,event,first.append last⟩
  | elapsed =>
    obtain ⟨tr,out,run,n,restored,_,event,last⟩ :=
      release_idle_stage a h route.1 space abi safe route.2 0 clear current area handler output
    exact ⟨tr,out,.expired run,by omega,restored,event,last.widen (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
