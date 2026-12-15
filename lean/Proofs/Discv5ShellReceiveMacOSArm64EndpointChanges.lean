import Proofs.Discv5ShellReceiveMacOSArm64ReplayPeer
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveFrameStage

namespace Discv5.ShellReceive.MacOS.ARM64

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


theorem endpoint_changes {input output sp : Address} {edits : ByteEdits}
    (h : Perform c.base c.exports s (.endpoint input output sp) tr t)
    (safe : ∀ w ∈ edits, (Action.endpoint input output sp).apart c.base w.1) :
    Perform c.base c.exports (changeBytes edits s) (.endpoint input output sp) tr
      (changeBytes edits t) :=
  ByteEdits.both (P := fun u v => Perform c.base c.exports u (.endpoint input output sp) tr v)
    h (fun _ _ run w m => run.commute w.2 (safe w m))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
