import Proofs.Discv5ShellReceiveMacOSArm64NativeExchange
import Proofs.Discv5ShellReceiveMacOSArm64NoQueuePhysical
import Proofs.Discv5ShellReceiveMacOSArm64RegistrationFailurePhysical
import Proofs.Discv5ShellReceiveMacOSArm64SinglePhysical
import Proofs.Discv5ShellReceiveMacOSArm64IdlePhysical
import Proofs.Discv5ShellReceiveMacOSArm64DatagramPhysical
import Proofs.Discv5ShellReceiveMacOSArm64NoSetPhysical
import Proofs.Discv5ShellReceiveMacOSArm64SelectedIdlePhysical
import Proofs.Discv5ShellReceiveMacOSArm64SelectedDatagramPhysical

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

/-- Choose the contracts from the native inputs alone. A timed socket
response must finish teardown before invoking recvfrom. -/
def ResponseData.contracts (lead : List Contract) : Response i samples → List Contract
  | .single _ poll out _ wait lookup udp =>
    let ctx := (context i.s i.exports i.process)
    (lead ++ [singleCheck ctx ((i.s.mem.read64 (i.s.readReg64 .x0)).truncate 32)
      (samples.wait i.s) wait out]) ++ singleTailChecks ctx poll udp.abi lookup udp.reply
  | .noQueue _ _ abi r _ =>
    lead ++ failedOpenChecks (context i.s i.exports i.process) i.old abi r
  | .registration _ _ q reg out _ _ =>
    lead ++ registrationFailureChecks (context i.s i.exports i.process) i.old q.queue q.abi q.opened reg out
  | .pair _ _ r poll out _ udp =>
    let ctx := (context i.s i.exports i.process)
    let calls := lead ++ pollChecks ctx i.old r.abi r.opened r.reg r.result r.wait out
    match poll with
    | .socket .. =>
      (calls ++ releaseChecks ctx i.old r.queue r.abi.release) ++
        datagramChecks ctx udp.abi r.abi.lookup udp.reply
    | _ => calls ++ idlePairChecks ctx i.old r.queue poll r.abi.lookup r.abi.release
  | .noSet _ _ r err _ =>
    let ctx := (context i.s i.exports i.process)
    let words := selectWords (readFD i.req).toNat (timerFD r.queue).toNat
    (lead ++ pollChecks ctx i.old r.abi r.opened r.reg r.result r.wait r.output) ++
      noSetChecks ctx i.old r.queue r.choice words err r.abi.lookup r.abi.release
  | .selected _ _ r a result out udp =>
    let ctx := (context i.s i.exports i.process)
    let calls := (lead ++ pollChecks ctx i.old r.abi r.opened r.reg r.result r.wait r.output) ++
      selectChecks ctx i.old (r.fallback a).choice a.addr (readFD i.req) (timerFD r.queue) out
    match result with
    | .socket .. =>
      (calls ++ heapReleaseChecks ctx i.old r.queue a.addr a.free r.abi.release) ++
        datagramChecks ctx udp.abi r.abi.lookup udp.reply
    | _ => calls ++ selectedIdleChecks ctx i.old r.queue result a.addr a.free
        r.abi.lookup r.abi.release

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
