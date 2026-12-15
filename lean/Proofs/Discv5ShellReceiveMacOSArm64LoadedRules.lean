import Proofs.Discv5ShellReceiveMacOSArm64PhysicalCut
import Proofs.Discv5ShellReceiveMacOSArm64PhysicalBound
import Proofs.Discv5ShellReceiveMacOSArm64Delivered
import Proofs.Discv5ShellReceiveMacOSArm64PhysicalAmbient
import Proofs.Discv5ShellReceiveMacOSArm64ExchangeABI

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

variable {trace : Trace} {schedule : List Binding.Event} {xs : List Observation}

/-- For a given schedule of native results and loader resolutions, every
prefix extends to the same external boundary. -/
def Determinate (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace)
    (xs : List Observation) (schedule : List Binding.Event) (t : State) :=
  (∀ other ys v, Physical i.s i.exports i.api l.binder samples l.writes other ys schedule v →
    ExternalPC i.s.pc v.pc → tr.start.entry = other.start.entry ∧ tr.start.clock = other.start.clock ∧
    xs = ys ∧ t = v) ∧
  (∀ other ys used v, Physical i.s i.exports i.api l.binder samples l.writes other ys used v →
    (∃ suffix, schedule = used ++ suffix) →
    other.start.entry = tr.start.entry ∧ other.start.clock = tr.start.clock ∧ ys.length ≤ xs.length ∧
      ∃ suffix remaining, xs = ys ++ suffix ∧ schedule = used ++ remaining ∧
        Binding.Run i.s.pc (i.s.readReg64 .lr) l.binder i.exports v suffix remaining t)

theorem determinate (g : Grants i) (load : LoadGrants watch i l)
    (h : Physical i.s i.exports i.api l.binder samples l.writes trace xs schedule t)
    (last : ExternalPC i.s.pc t.pc) : Determinate i l samples trace xs schedule t :=
  ⟨fun _ _ _ run endPC => Physical.unique g.entry.wait load.binder load.layout h run last endPC,
   fun _ _ _ _ part fits => Physical.bounded g.entry.wait load.binder load.layout h last part fits⟩

/-- Moving a separate byte write across the run preserves its instruction
trace. The same simulation holds at each instruction boundary. -/
def PeerStable (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace)
    (xs : List Observation) (schedule : List Binding.Event) (t : State) :=
  ∀ a, PhysicalSeparate i.s tr xs schedule a → ∀ b : BitVec 8,
    Physical i.s i.exports i.api l.binder samples (l.writes ++ [(a,b)]) tr xs
      (schedule.map (Binding.changeEvent a b)) (patch t a b) ∧
    ∀ n, n ≤ tr.start.entry.length + tr.start.clock.length + xs.length →
      ∃ mid, PhysicalCut l.binder xs i.s i.exports i.api samples tr (changeBytes l.writes i.s) n mid ∧
        PhysicalCut l.binder xs i.s i.exports i.api samples tr (patch (changeBytes l.writes i.s) a b) n (patch mid a b)

theorem peer_stable (g : Grants i) (load : LoadGrants watch i l)
    (h : Physical i.s i.exports i.api l.binder samples l.writes trace xs schedule t) :
    PeerStable i l samples trace xs schedule t := by
  have safe : ∀ w ∈ l.writes, Clock.Elsewhere (Now.childState i.s) w.1 :=
    fun w m => (load.initial.safe w m).clock
  intro a away b
  exact ⟨Physical.peer g.entry.wait h safe away b,
    Physical.prefix_peer g.entry.wait h safe away b⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
