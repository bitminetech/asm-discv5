import Proofs.Discv5ShellReceiveMacOSArm64EndpointLoaded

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


theorem sender_endpoint_stage (h : Active c s) (pc : s.pc = sitePC c.base 189)
    (ok : (s.readReg64 .x0).getLsbD 63 = false)
    (current : LoadedAt c s l) (area : LoadArea watch c) (child : ChildArea watch c) (output : ReceiveArea watch c)
    (entry : Discv5.ShellEndpoint.ARM64.Entry .macos (senderChild c.base s))
    (body : Discv5.ShellEndpoint.ARM64.Completed .macos (LocalCall.endpoint.target c.base)
      (LocalCall.endpoint.link c.base) (senderChild c.base s) tr t)
    (bound : tr.length ≤ 26) (frame : Discv5.ShellEndpoint.ARM64.Frame (senderChild c.base s) t) :
    Stage watch c s t l l 31 [endpointCheck c] := by
  obtain ⟨target,link,args,first⟩ := sender_child_stage h pc ok current area
  have after := first.loaded.endpoint output args frame
  have run : Perform c.base c.exports (senderChild c.base s) (endpointAction c) tr t := by
    rw [← args]
    exact .endpoint target entry link body
  exact first.append (endpoint_stage first.loaded after child run bound)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
