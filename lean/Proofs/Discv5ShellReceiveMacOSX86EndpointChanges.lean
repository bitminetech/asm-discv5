import Proofs.Discv5ShellReceiveMacOSX86ReplayPeer
import Proofs.Discv5ShellReceiveMacOSX86ReceiveFrameStage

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


theorem endpoint_changes {input output stack : Val} {edits : ByteEdits}
    (h : Perform s.rip exports u (.endpoint input output stack) xs v)
    (safe : ∀ w ∈ edits, (Action.endpoint input output stack).apart s.rip w.1) :
    Perform s.rip exports (changeBytes edits u) (.endpoint input output stack) xs
      (changeBytes edits v) :=
  ByteEdits.both (P := fun a b => Perform s.rip exports a (.endpoint input output stack) xs b)
    h (fun _ _ run w m => run.commute w.2 (safe w m))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
