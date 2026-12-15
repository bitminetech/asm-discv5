import Proofs.Discv5ShellReceiveMacOSArm64Protected
import Proofs.Discv5ShellReceiveMacOSArm64LoadedRules
import Proofs.Discv5ShellReceiveMacOSArm64CompletedLoaded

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

/-- Count the entry, the checked clock child and the loaded body, including
the endpoint child, cleanup instructions, stubs and helpers. -/
def AtBoundary (watch : Address → Prop) (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace)
    (xs : List Observation) (schedule : List Binding.Event) (t : State) :=
  Physical i.s i.exports i.api l.binder samples l.writes tr xs schedule t ∧ ExternalPC i.s.pc t.pc ∧
    tr.start.entry.length + tr.start.clock.length + xs.length ≤ 744 ∧ Ambient i.s t ∧
    Determinate i l samples tr xs schedule t ∧ PeerStable i l samples tr xs schedule t ∧
    ProtectedTrace watch i tr xs schedule

variable {trace : Trace} {schedule : List Binding.Event} {xs : List Observation}

theorem at_boundary (g : Grants i) (load : LoadGrants watch i l)
    (path : Physical i.s i.exports i.api l.binder samples l.writes trace xs schedule t)
    (last : ExternalPC i.s.pc t.pc) (front : trace.length ≤ 318)
    (body : xs.length ≤ 426) (safe : ProtectedTrace watch i trace xs schedule) :
    AtBoundary watch i l samples trace xs schedule t := by
  refine ⟨path,last,?_,path.ambient g.entry.wait (fun w m => (load.initial.safe w m).clock),
    determinate g load path last,peer_stable g load path,safe⟩
  simp only [Trace.length,StartTrace.length] at front
  omega

def ReturnedLoaded (watch : Address → Prop) (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace) (event : Event) :=
  ∃ xs schedule t, AtBoundary watch i l samples tr xs schedule t ∧
    ReturnABI i.s t ∧ EventImage t.mem (i.s.readReg64 .x2) event ∧
    ∀ other ys v, Physical i.s i.exports i.api l.binder samples l.writes other ys schedule v →
      ExternalPC i.s.pc v.pc →
      ReturnABI i.s v ∧ EventImage v.mem (i.s.readReg64 .x2) event ∧
      other.start.entry.length + other.start.clock.length + ys.length ≤ 744

theorem Delivered.returned {r : Response i samples} {event : Event}
    (done : Delivered watch r l trace event) (g : Grants i) (load : LoadGrants watch i l)
    {limit : Nat} {result : State}
    (measured : Measured i.s i.exports i.api samples trace result limit)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr)) (front : trace.length ≤ 318) :
    ReturnedLoaded watch i l samples trace event := by
  obtain ⟨_,clockDest,_,_,v,_,_,_,_,frame,img,bound,_,_,_,_,cert,path⟩ := done
  have last : ExternalPC i.s.pc v.pc := by rw [frame.pc];exact outside
  have safe := (protected_start g load measured (timebaseReturn clockDest.mem (savedBase i.s+216) samples.params.numerator samples.params.denominator)).extend cert.readsWrites cert.effects
  have endState := at_boundary g load path last front bound safe
  have abi := return_abi frame endState.2.2.2.1
  refine ⟨_,_,v,endState,abi,img,?_⟩
  intro other ys u run final
  obtain ⟨first,second,rfl,rfl⟩ := endState.2.2.2.2.1.1 _ _ _ run final
  rw [← first,← second]
  exact ⟨abi,img,endState.2.2.1⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
