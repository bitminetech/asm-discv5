import Proofs.Discv5ShellReceiveMacOSX86LoadedRules
import Proofs.Discv5ShellReceiveMacOSX86Delivered
import Proofs.Discv5ShellReceiveMacOSX86GuardAccess
import Proofs.Discv5ShellReceiveMacOSX86EntryApart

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

variable {watch : Val → Prop} {trace : Trace}
    {front body : List Access} {before after : List Binding.Event}

/-- Every watched byte remains separate from the entry, clock child,
body instructions and external calls of this loaded prefix. -/
def ProtectedTrace (watch : Val → Prop) (i : Input) (trace : Trace)
    (xs : List Access) (events : List Binding.Event) :=
  ∀ a, watch a → PhysicalSeparate i.s trace xs events a

theorem ProtectedTrace.extend (p : ProtectedTrace watch i trace front before)
    (code : ∀ o ∈ body, SafeAccess watch o)
    (events : ∀ ev ∈ after, SafeBoundary watch i.s.rip ev) :
    ProtectedTrace watch i trace (front ++ body) (before ++ after) := by
  intro a ha
  have h := p a ha
  refine ⟨h.before,h.now,?_,?_⟩
  · intro o ho
    exact (List.mem_append.mp ho).elim (h.body o) (fun m => code o m a ha)
  intro ev m
  exact (List.mem_append.mp m).elim (h.boundaries ev) (fun e => events ev e a ha)

theorem protected_start {limit : Nat} (g : Loans i) (load : LoadGrants watch i l)
    (measured : Measured i.s i.exports i.api c trace t limit) :
    ProtectedTrace watch i trace (guardTrace i.s) [] := by
  intro a ha
  have h := load.before a ha
  obtain ⟨_,run,_⟩ := measured.2
  exact ⟨run.entry_apart g.entry.start.entry h.code h.saves h.link,h.clock,h.guard,
    fun _ m => nomatch m⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
