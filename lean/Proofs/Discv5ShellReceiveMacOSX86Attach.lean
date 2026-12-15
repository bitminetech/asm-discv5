import Proofs.Discv5ShellReceiveMacOSX86InitialLoader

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

variable {tr : Trace} {schedule : List Binding.Event} {k : Loader} {edits : ByteEdits}
    {checks : List Contract} {bound : Nat}

theorem Stage.attach (path : Stage watch s exports u v l k bound checks)
    (front : Physical s exports api l.binder c edits tr xs schedule (changeBytes l.writes u)) :
    ∃ ys events, ys.length ≤ bound ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) checks ∧
      Physical s exports api l.binder c edits tr (xs ++ ys) (schedule ++ events)
        (changeBytes k.writes v) := by
  obtain ⟨ys,events,len,h⟩ := path.path
  exact ⟨ys,events,len,h,front.append h.run⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
