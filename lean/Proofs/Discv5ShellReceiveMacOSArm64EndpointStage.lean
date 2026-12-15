import Proofs.Discv5ShellReceiveMacOSArm64EndpointChanges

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


def endpointAction (c : Context) : Action :=
  .endpoint (c.sp+64) (c.event+16) c.sp

def endpointCheck (c : Context) : Contract :=
  fun _ act => act = endpointAction c

def ChildArea (c : Context) :=
  ∀ a, Binding.LoaderByte (c.base-Linked.base) c.sp a → (endpointAction c).apart c.base a

theorem endpoint_stage (current : LoadedAt c s l) (after : LoadedAt c t l) (child : ChildArea c)
    (run : Perform c.base c.exports s (endpointAction c) tr t) (bound : tr.length ≤ 26) :
    Stage c s t l l 26 [endpointCheck c] := by
  have path := endpoint_changes (c := c) (edits := l.writes) run
    (fun w m => child _ (current.support w m))
  exact ⟨rfl,after,tr,_,bound,.child (a := endpointAction c) rfl path⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
