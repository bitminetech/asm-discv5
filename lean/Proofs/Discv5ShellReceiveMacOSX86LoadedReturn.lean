import Proofs.Discv5ShellReceiveMacOSX86Protected
import Proofs.Discv5ShellReceiveMacOSX86LoadedRules
import Proofs.Discv5ShellReceiveMacOSX86CompletedLoaded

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

open Discv5.ShellReceive.X86_64.Linux (EventImage)

/-- Count the entry, the checked clock child and the loaded body, including
the endpoint child, cleanup instructions, stubs and helpers. -/
def AtBoundary (watch : Val → Prop) (i : Input) (l : Loader) (c : ClockReply) (tr : Trace)
    (xs : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  Physical i.s i.exports i.api l.binder c l.writes tr xs schedule t ∧ ExternalPC i.s.rip t.rip ∧
    tr.entry.length + tr.clock.length + xs.length ≤ 511 ∧ Ambient i.s t ∧
    Determinate i l c tr xs schedule t ∧ PeerStable i l c tr xs schedule t ∧
    ProtectedTrace watch i tr xs schedule

variable {trace : Trace} {schedule : List Binding.Event}

theorem at_boundary (g : Loans i) (load : LoadGrants watch i l)
    (path : Physical i.s i.exports i.api l.binder c l.writes trace xs schedule t)
    (last : ExternalPC i.s.rip t.rip) (front : trace.length ≤ 228)
    (body : xs.length ≤ 283) (safe : ProtectedTrace watch i trace xs schedule) :
    AtBoundary watch i l c trace xs schedule t := by
  refine ⟨path,last,?_,path.ambient,
    determinate g load path last,peer_stable g load path,safe⟩
  simp only [Trace.length] at front
  omega

def ReturnedLoaded (watch : Val → Prop) (i : Input) (l : Loader) (c : ClockReply) (tr : Trace) (event : Event) :=
  ∃ xs schedule t, AtBoundary watch i l c tr xs schedule t ∧
    ReturnABI i.s t ∧ EventImage i.s t event ∧
    ∀ other ys v, Physical i.s i.exports i.api l.binder c l.writes other ys schedule v →
      ExternalPC i.s.rip v.rip →
      ReturnABI i.s v ∧ EventImage i.s v event ∧
      other.entry.length + other.clock.length + ys.length ≤ 511

theorem Delivered.returned {r : Response i c} {event : Event}
    (done : Delivered watch r l trace event) (g : Loans i) (load : LoadGrants watch i l)
    {limit : Nat} {result : Cpu}
    (measured : Measured i.s i.exports i.api c trace result limit)
    (outside : ExternalPC i.s.rip (continuation i.s)) (front : trace.length ≤ 228) :
    ReturnedLoaded watch i l c trace event := by
  obtain ⟨_,v,_,_,_,_,frame,img,bound,cert,path⟩ := done
  have last : ExternalPC i.s.rip v.rip := by rw [frame.pc];exact outside
  have safe := (protected_start g load measured).extend cert.readsWrites cert.effects
  have endState := at_boundary g load path last front bound safe
  have abi := return_abi frame g.entry.start.entry.forward endState.2.2.2.1
  refine ⟨_,_,v,endState,abi,img,?_⟩
  intro other ys u run final
  obtain ⟨first,second,rfl,rfl⟩ := endState.2.2.2.2.1.1 _ _ _ run final
  rw [← first,← second]
  exact ⟨abi,img,endState.2.2.1⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
