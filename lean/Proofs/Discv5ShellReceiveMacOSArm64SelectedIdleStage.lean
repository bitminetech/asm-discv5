import Proofs.Discv5ShellReceiveMacOSArm64HeapIdleStage
import Proofs.Discv5ShellReceiveMacOSArm64ErrorExitStage
import Proofs.Discv5ShellReceiveMacOSArm64SelectedIdle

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
open Cleanup (FreeABI)
variable {old : CancelState} {q : Queue} {origin due : Nat} {p : Address}

noncomputable def Loader.afterSelectedIdle (l : Loader) (c : Context) (reg : SelectCompletion due origin) :=
  match reg with
  | .error .. => (l.advance c Service.timerErrno.image).heapReleased c
  | _ => l.heapReleased c

def selectedIdleChecks (c : Context) (old : CancelState) (q : Queue) (reg : SelectCompletion due origin)
    (p : Address) (free : Cleanup.FreeABI) (get : ABICompletion) (abi : ReleaseABI) :=
  match reg with
  | .error .. => lookupCheck c 144 get :: heapReleaseChecks c old q p free abi
  | _ => heapReleaseChecks c old q p free abi

theorem idle_selected_stage (a : Area c) (h : Active c s) (space : HeapSpace c s.mem old q p)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 23) = 0) {r : SelectCompletion due origin} {event : Event}
    (finish : SelectIdle r event) (route : SelectRoute c s r)
    (get : ABICompletion) (free : FreeABI) (abi : ReleaseABI)
    (current : LoadedAt c s l) (area : LoadArea watch c) (handler : HandlerArea watch c) (output : IdleArea watch c)
    (room : NestedArea c) (write : NestedWrite c s.mem) :
    ∃ tr out, IdleAfterSelect c s old q p get free abi tr out ∧ tr.length ≤ 52 ∧ Reloaded s out ∧
      EventImage out.mem c.event event ∧ Stage watch c s out l (l.afterSelectedIdle c r) 92
        (selectedIdleChecks c old q r p free get abi) := by
  cases finish with
  | error err valid =>
    have val : err.toBitVec.zeroExtend 64 = (UInt64.ofNat err.toNat).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    obtain ⟨front,v,call,k,act,site,f,flags,code,first⟩ :=
      lookup_stage Service.timerErrno loads_timed h route.1 get current area
    rw [route.2.2,val] at code
    have zero : v.readReg32 (.gpr 22) = 0 := (congrArg (BitVec.truncate 32) flags).trans route.2.1
    obtain ⟨tail,out,run,n,restored,event,last⟩ :=
      heap_idle_stage a act site (by rw [f.memory];exact space) free abi safe zero _ code
        first.loaded area handler output room (by rw [f.memory]; exact write)
    exact ⟨_,out,.error call run,by simp [n,k],f.saved.reload restored,event,first.append last⟩
  | queue =>
    obtain ⟨tr,out,run,n,restored,event,last⟩ :=
      heap_idle_stage a h route.1 space free abi safe route.2 0 clear current area handler output room write
    exact ⟨tr,out,.expired run,by omega,restored,event,last.widen (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
