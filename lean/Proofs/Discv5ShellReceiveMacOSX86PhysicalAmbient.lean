import Proofs.Discv5ShellReceiveMacOSX86LinkedAmbient
import Proofs.Discv5ShellReceiveMacOSX86Physical
import Proofs.Discv5ShellReceiveMacOSX86EditedClock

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


variable {binder : Val} {edits : ByteEdits} {schedule : List Binding.Event} {trace : Trace}

theorem Physical.ambient (h : Physical s exports api binder c edits trace xs schedule t) :
    Ambient s t := by
  obtain ⟨start,_,now,body⟩ := h
  have initial : Ambient s (changeBytes edits s) :=
    ByteEdits.preserve (put := patch) (P := Ambient s) (.refl _)
      (fun _ prev _ _ => prev.trans ⟨rfl,rfl,rfl,rfl⟩)
  exact initial.trans ((linked_ambient start).trans ((clock_ambient now.1).trans (binding_ambient body)))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
