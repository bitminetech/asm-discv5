import Proofs.Discv5ShellReceiveMacOSArm64LoadedRules
import Proofs.Discv5ShellReceiveMacOSArm64Delivered
import Proofs.Discv5ShellReceiveMacOSArm64GuardAccess
import Proofs.Discv5ShellReceiveMacOSArm64EntryApart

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

variable {watch : Address → Prop} {trace : Trace}
    {front body : List Observation} {before after : List Binding.Event}

/-- Every watched byte remains separate from the entry, clock child,
body instructions and external calls of this loaded prefix. -/
def ProtectedTrace (watch : Address → Prop) (i : Input) (trace : Trace)
    (xs : List Observation) (events : List Binding.Event) :=
  ∀ a, watch a → PhysicalSeparate i.s trace xs events a

theorem ProtectedTrace.extend (p : ProtectedTrace watch i trace front before)
    (code : ∀ o ∈ body, SafeAccess watch o)
    (events : ∀ ev ∈ after, SafeBoundary watch i.s.pc ev) :
    ProtectedTrace watch i trace (front ++ body) (before ++ after) := by
  intro a ha
  have h := p a ha
  refine ⟨h.before,h.now,?_,?_⟩
  · intro o ho
    exact (List.mem_append.mp ho).elim (h.body o) (fun m => code o m a ha)
  intro ev m
  exact (List.mem_append.mp m).elim (h.boundaries ev) (fun e => events ev e a ha)

theorem protected_start {limit : Nat} (g : Grants i) (load : LoadGrants watch i l)
    (measured : Measured i.s i.exports i.api samples trace t limit)
    (reply : ServiceReturn) :
    let s := i.s
    let ctx := context s i.exports i.process
    ProtectedTrace watch i trace (firstPath s (l.flags timebaseImport.pointerSlot))
      (l.events ctx timebaseImport ++
        [.inl (.native .timebase (.timebase (savedBase s+216)) (savedBase s)
          (sitePC s.pc 13) samples.scale reply)]) := by
  intro s ctx a ha
  have h := load.before a ha
  have mem : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  have sep := load.area.routes.ordinary a ha _ mem
  obtain ⟨_,run,_⟩ := measured.2
  refine ⟨run.entry_apart g.entry.wait h.code h.frame,h.clock,?_,?_⟩
  · intro o ho
    rcases List.mem_append.mp ho with guard | route
    · exact h.guard _ guard
    split at route
    · exact sep.safe _ route
    · exact sep.toStubApart.safe _ route
  intro ev he
  rcases List.mem_append.mp he with bind | native
  · exact safe_resolve (base := i.s.pc) (fun a ha => load.area.routes.ordinary a ha _ mem) ev bind a ha
  obtain rfl := List.mem_singleton.mp native
  trivial

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
