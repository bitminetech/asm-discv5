import Proofs.Discv5ShellReceiveMacOSArm64ReachPause
import Proofs.Discv5ShellReceiveMacOSArm64Measured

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

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

def PauseChecked (watch : Address → Prop) (p : Pause i samples) (l : Loader) :=
  ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api samples tr v 240 ∧ p.ownership v ∧
    StartSafe i.s i.api tr.start v ∧
    p.arrival watch l tr

theorem paused_loaded (g : Grants i) (load : LoadGrants watch i l)
    (p : Pause i samples) (heap : p.heap watch) : PauseChecked watch p l := by
  obtain ⟨tr,v,path,measured,owner,safe⟩ := paused_replay g load.layout p
  obtain ⟨_,run,_⟩ := measured.2
  obtain ⟨op,pc⟩ := pause_target p path
  exact ⟨tr,v,path,measured,owner,safe,
    reach_pause g load run (by rw [pc];exact load.layout op) p heap⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
