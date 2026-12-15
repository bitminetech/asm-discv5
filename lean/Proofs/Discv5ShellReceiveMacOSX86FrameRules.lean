import Proofs.Discv5ShellReceiveMacOSX86Coverage
import Proofs.Discv5ShellReceiveMacOSGuardedFrame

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

open Discv5.Bucket.X86_64 (writeN_outside)

def readAt (a : Val) (s : Cpu) := s.mem.read a

variable {a : Val} {watch : Val → Prop}

theorem frame_rules (layout : ExportLayout i.s.rip i.exports)
    (loader : ExternalPC i.s.rip l.binder) (ha : watch a) :
    FrameRules (readAt a) (SafeAccess watch) (SafeBoundary watch i.s.rip)
      (LinkedStep i.s.rip (continuation i.s)) (Perform i.s.rip i.exports)
      (Binding.ResolveEvent i.s.rip l.binder i.exports) := by
  refine ⟨Binding.rules loader layout,?_,?_⟩
  · intro u o v step safe
    exact step.frame (safe a ha).2.2
  intro u b ys v path bound
  obtain ⟨j,p⟩ := b
  obtain ⟨_,_,_,_,_,rfl⟩ := path
  have slot := (bound a ha).1
  exact writeN_outside _ _ _ (i.exports j.symbol) 8 slot

theorem loaded_frame_rules (load : LoadGrants watch i l) (ha : watch a) :
    FrameRules (readAt a) (SafeAccess watch) (SafeBoundary watch i.s.rip)
      (LinkedStep i.s.rip (continuation i.s)) (Perform i.s.rip i.exports)
      (Binding.ResolveEvent i.s.rip l.binder i.exports) :=
  frame_rules load.layout load.binder ha

abbrev Keeps (i : Input) (a : Val) := FrameCheck (readAt a) (Perform i.s.rip i.exports)
abbrev KeepsAll (i : Input) (a : Val) := FrameList (readAt a) (Perform i.s.rip i.exports)

theorem expects_keeps {stack link : Val} {effect : Cpu → Return → Prop}
    (frame : ∀ u reply, request op u = arg → effect u reply → reply.memory.read a = u.mem.read a) :
    Keeps i a (expects op arg stack link abi effect) := by
  intro u act ys v ok run
  obtain ⟨requestEq,reply,rfl,effect⟩ := ok
  cases run with
  | native => exact frame _ _ requestEq effect

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
