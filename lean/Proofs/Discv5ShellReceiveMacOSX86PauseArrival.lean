import Proofs.Discv5ShellReceiveMacOSX86Interrupted
import Proofs.Discv5ShellReceiveMacOSX86Delivered
import Proofs.Discv5ShellReceiveMacOSX86SingleCut
import Proofs.Discv5ShellReceiveMacOSX86SingleReceiving
import Proofs.Discv5ShellReceiveMacOSX86RegistrationCut
import Proofs.Discv5ShellReceiveMacOSX86PairCut
import Proofs.Discv5ShellReceiveMacOSX86ReceivingPhysical
import Proofs.Discv5ShellReceiveMacOSX86SelectCut
import Proofs.Discv5ShellReceiveMacOSX86SelectedReceivingPhysical
import Proofs.Discv5ShellReceiveMacOSX86EnableTimerCut
import Proofs.Discv5ShellReceiveMacOSX86EnableSelectCut

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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

def PauseData.heap (watch : Val → Prop) : Pause i c → Prop
  | .selected _ _ r a | .selectedSocket _ _ r a .. =>
    BitmapArea watch i.s i.process a.ptr (socketWord i.s) r.q.fd.toBitVec
  | _ => True

/-- Take the export-entry path for exactly the requested suspension.
The two acquisitions also have an earlier cancellation point when the
thread restores its initial cancellation mode with a live handler. -/
def PauseData.arrival (watch : Val → Prop) (l : Loader) (tr : Trace) : Pause i c → Prop
  | .single _ => AtSinglePoll watch i.s i.exports i.api c l tr
  | .singleSocket _ _ _ out _ wait =>
    AtSingleReceive watch i.s i.exports i.api c l tr i.process i.req wait out
  | .registration due _ q abi =>
    AtRegisterCall watch i.s i.exports i.api c l tr i.process i.req i.table q.q i.old q.opened due abi ∧
    AtTimerEnable watch i.s i.exports i.api c l tr i.process i.req i.table q.q i.old q.opened due abi
  | .pair due _ r =>
    AtPairPoll watch i.s i.exports i.api c l tr i.process i.req i.table r.q i.old r.opened due r.abi.poll r.reg r.result
  | .pairSocket due _ r x y ready out =>
    AtPairReceive watch i.s i.exports i.api c l tr i.process i.req i.table r.q i.old r.opened due r.abi
      r.reg r.result x y ready out
  | .selected due _ r a =>
    AtSelectCall watch i.s i.exports i.api c l tr i.process i.req i.table r.q due r.fallback a.ptr a.abi ∧
    AtBitmapEnable watch i.s i.exports i.api c l tr i.process i.req i.table r.q due r.fallback a.ptr
  | .selectedSocket due _ r a timer out =>
    AtSelectedReceive watch i.s i.exports i.api c l tr i.process i.req i.table r.q due r.fallback
      i.owners a timer out

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
