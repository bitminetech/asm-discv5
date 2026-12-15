import Proofs.Discv5ShellReceiveMacOSArm64Interrupted
import Proofs.Discv5ShellReceiveMacOSArm64Delivered
import Proofs.Discv5ShellReceiveMacOSArm64SingleCut
import Proofs.Discv5ShellReceiveMacOSArm64SingleReceiving
import Proofs.Discv5ShellReceiveMacOSArm64RegistrationCut
import Proofs.Discv5ShellReceiveMacOSArm64PairCut
import Proofs.Discv5ShellReceiveMacOSArm64ReceivingPhysical
import Proofs.Discv5ShellReceiveMacOSArm64SelectCut
import Proofs.Discv5ShellReceiveMacOSArm64SelectedReceivingPhysical
import Proofs.Discv5ShellReceiveMacOSArm64EnableTimerCut
import Proofs.Discv5ShellReceiveMacOSArm64EnableSelectCut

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

def PauseData.heap (watch : Address → Prop) : Pause i samples → Prop
  | .selected _ _ r a | .selectedSocket _ _ r a .. =>
    BitmapArea watch (context i.s i.exports i.process) a.addr (readFD i.req) (timerFD r.queue)
  | _ => True

/-- Take the export-entry path for exactly the requested suspension.
The two acquisitions also have an earlier cancellation point when the
thread restores its initial cancellation mode with a live handler. -/
def PauseData.arrival (watch : Address → Prop) (l : Loader) (tr : Trace) : Pause i samples → Prop
  | .single _ => AtSinglePoll watch i.s i.exports i.api samples l tr i.process
  | .singleSocket _ _ _ out _ wait =>
    AtSingleReceive watch i.s i.exports i.api samples l tr i.process i.req wait out
  | .registration due _ q =>
    AtRegisterCall watch i.s i.exports i.api samples l tr i.process i.req i.table q.queue i.old q.opened due q.abi.setup ∧
    AtTimerEnable watch i.s i.exports i.api samples l tr i.process i.req i.table q.queue i.old q.opened q.abi.setup
  | .pair due _ r =>
    AtPairPoll watch i.s i.exports i.api samples l tr i.process i.req i.table r.queue i.old r.opened due r.abi r.reg r.result
  | .pairSocket due _ r x y ready out =>
    AtPairReceive watch i.s i.exports i.api samples l tr i.process i.req i.table r.queue i.old r.opened due r.abi
      r.reg r.result r.wait x y ready out
  | .selected due _ r a =>
    AtSelectCall watch i.s i.exports i.api samples l tr i.process i.req i.table r.queue due (r.fallback a) a.addr ∧
    AtBitmapEnable watch i.s i.exports i.api samples l tr i.process i.req i.table r.queue due (r.fallback a) a.addr
  | .selectedSocket due _ r a timer out =>
    AtSelectedReceive watch i.s i.exports i.api samples l tr i.process i.req i.table r.queue due (r.fallback a)
      a.addr timer out

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
