import Proofs.Discv5ShellReceiveMacOSX86ReturnMemory
import Proofs.Discv5ShellReceiveMacOSX86CallbackAudit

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

variable {watch : Val → Prop} {q : Queue} {bitmap : Val} {anchor u : Cpu}
    {free : Cleanup.FreeABI} {release : ReleaseABI}


theorem callback_keeps (load : CallbackLoad watch i.s anchor u i.exports i.process l) {a : Val} (ha : watch a) :
    KeepsAll i a (callbackChecks anchor u i.process q bitmap free release) := by
  have err := (load.area.data a (.inr ha)).2.2
  have close : Keeps i a (closeCheck anchor i.process
      q.fd.toUInt32 (continuation u) release.close release.result) := by
    apply expects_keeps
    intro v reply _ ok
    exact (ok.2 a).trans (Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 4 err)
  unfold callbackChecks
  dsimp only
  split
  · exact .cons close .nil
  refine FrameList.cons ?_ (.cons close .nil)
  apply expects_keeps
  intro v reply _ ok
  exact (ok.2 a).trans (Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 4 err)

def CallbackSafety (watch : Val → Prop) (i : Input) (l : Loader) (s : Cpu)
    (xs : List Access) (events : List Binding.Event) (t : Cpu) :=
  (∀ a, watch a → t.mem.read a = s.mem.read a) ∧
  ∀ hidden : Val → Prop, (∀ a, hidden a → watch a) →
    ∀ edits, Confined hidden edits → ∀ other, Aligned (Binding.PublicEvent hidden) events other →
      ∃ v, Binding.Run i.s.rip (continuation i.s) l.binder i.exports (changeBytes edits s) xs other v ∧ PrivateDifference hidden t v

theorem callback_safety {start finish : Cpu} {path : List Access} {events : List Binding.Event}
    (layout : ExportLayout i.s.rip i.exports) (loader : ExternalPC i.s.rip l.binder)
    (load : CallbackLoad watch i.s anchor u i.exports i.process l)
    (h : Guarded (SafeAccess watch) (SafeBoundary watch i.s.rip)
      (LinkedStep i.s.rip (continuation i.s)) (Perform i.s.rip i.exports)
      (Binding.ResolveEvent i.s.rip l.binder i.exports) start path events finish
      (callbackChecks anchor u i.process q bitmap free release)) : CallbackSafety watch i l start path events finish := by
  constructor
  · intro a ha
    exact (frame_rules (i := i) (l := l) layout loader ha).guarded h (callback_keeps load ha)
  intro hidden inside edits ok other same
  obtain ⟨writes,safe,changed⟩ :=
    (Binding.private_simulation i.s.rip (continuation i.s) l.binder i.exports).run h.run
      (fun o m a ha => h.readsWrites o m a (inside a ha))
      (fun e m a ha => h.effects e m a (inside a ha)) same ok
  exact ⟨_,changed,private_difference safe _⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
