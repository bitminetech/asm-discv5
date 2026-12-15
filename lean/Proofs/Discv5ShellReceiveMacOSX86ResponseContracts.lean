import Proofs.Discv5ShellReceiveMacOSX86NativeExchange
import Proofs.Discv5ShellReceiveMacOSX86NoQueuePhysical
import Proofs.Discv5ShellReceiveMacOSX86RegistrationFailurePhysical
import Proofs.Discv5ShellReceiveMacOSX86SinglePhysical
import Proofs.Discv5ShellReceiveMacOSX86IdlePhysical
import Proofs.Discv5ShellReceiveMacOSX86DatagramPhysical
import Proofs.Discv5ShellReceiveMacOSX86NoSetPhysical
import Proofs.Discv5ShellReceiveMacOSX86SelectedIdlePhysical
import Proofs.Discv5ShellReceiveMacOSX86SelectedDatagramPhysical

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

/-- Choose the contracts from the native inputs alone. A timed socket
response must finish teardown before invoking recvfrom. -/
def ResponseData.contracts : Response i c → List Contract
  | .single _ poll out _ wait lookup udp =>
    [singleCheck i.s i.process (waitPlan i.s c) wait out] ++
      singleTailChecks i.s i.process poll udp.abi lookup udp.reply
  | .noQueue _ _ abi r _ =>
    queueChecks i.s i.process i.old abi.acquire r ++ failedOpenChecks i.s i.process i.old abi
  | .registration _ _ q abi _ out _ _ =>
    registrationFailureChecks i.s i.process i.old q.q abi q.opened out
  | .pair _ _ r poll out _ udp =>
    let calls := pollChecks i.s i.process i.old r.q r.abi.poll r.opened r.result out
    match poll with
    | .socket .. =>
      (calls ++ releaseChecks i.s i.process i.old r.q r.abi.release) ++
        datagramChecks i.s i.process udp.abi r.abi.lookup udp.reply
    | _ => calls ++ idlePairChecks i.s i.process i.old r.q poll r.abi.lookup r.abi.release
  | .noSet _ _ r err _ =>
    pollChecks i.s i.process i.old r.q r.abi.poll r.opened r.result r.output ++
      noSetChecks i.s i.process i.old r.q r.choice (socketWord i.s) err r.abi.lookup r.abi.release
  | .selected _ _ r a result out udp =>
    let calls := pollChecks i.s i.process i.old r.q r.abi.poll r.opened r.result r.output ++
      selectChecks i.s i.process i.old r.q r.choice a.abi a.ptr (socketWord i.s) out
    match result with
    | .socket .. =>
      (calls ++ heapReleaseChecks i.s i.process i.old r.q a.ptr a.free r.abi.release) ++
        datagramChecks i.s i.process udp.abi r.abi.lookup udp.reply
    | _ => calls ++ selectedIdleChecks i.s i.process i.old r.q result a.ptr a.free
        r.abi.lookup r.abi.release

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
