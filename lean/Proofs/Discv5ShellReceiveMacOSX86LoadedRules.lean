import Proofs.Discv5ShellReceiveMacOSX86PhysicalCut
import Proofs.Discv5ShellReceiveMacOSX86PhysicalBound
import Proofs.Discv5ShellReceiveMacOSX86Delivered
import Proofs.Discv5ShellReceiveMacOSX86PhysicalAmbient
import Proofs.Discv5ShellReceiveMacOSX86ExchangeABI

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

variable {trace : Trace} {schedule : List Binding.Event}

/-- For a given schedule of native results and loader resolutions, every
prefix extends to the same external boundary. -/
def Determinate (i : Input) (l : Loader) (c : ClockReply) (tr : Trace)
    (xs : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  (∀ other ys v, Physical i.s i.exports i.api l.binder c l.writes other ys schedule v →
    ExternalPC i.s.rip v.rip → tr.entry = other.entry ∧ tr.clock = other.clock ∧
    xs = ys ∧ t = v) ∧
  (∀ other ys used v, Physical i.s i.exports i.api l.binder c l.writes other ys used v →
    (∃ suffix, schedule = used ++ suffix) →
    other.entry = tr.entry ∧ other.clock = tr.clock ∧ ys.length ≤ xs.length ∧
      ∃ suffix remaining, xs = ys ++ suffix ∧ schedule = used ++ remaining ∧
        Binding.Run i.s.rip (continuation i.s) l.binder i.exports v suffix remaining t)

theorem determinate (g : Loans i) (load : LoadGrants watch i l)
    (h : Physical i.s i.exports i.api l.binder c l.writes trace xs schedule t)
    (last : ExternalPC i.s.rip t.rip) : Determinate i l c trace xs schedule t :=
  ⟨fun _ _ _ run endPC => Physical.unique g.entry.start.entry load.binder load.layout h run last endPC,
   fun _ _ _ _ part fits => Physical.bounded g.entry.start.entry load.binder load.layout h last part fits⟩

/-- Moving a separate byte write across the run preserves its instruction
trace. The same simulation holds at each instruction boundary. -/
def PeerStable (i : Input) (l : Loader) (c : ClockReply) (tr : Trace)
    (xs : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  ∀ a, PhysicalSeparate i.s tr xs schedule a → ∀ b : BitVec 8,
    Physical i.s i.exports i.api l.binder c (l.writes ++ [(a,b)]) tr xs
      (schedule.map (Binding.changeEvent a b)) (patch t a b) ∧
    ∀ n, n ≤ tr.entry.length + tr.clock.length + xs.length →
      ∃ mid, PhysicalCut l.binder xs i.s i.exports i.api c tr (changeBytes l.writes i.s) n mid ∧
        PhysicalCut l.binder xs i.s i.exports i.api c tr (patch (changeBytes l.writes i.s) a b) n (patch mid a b)

theorem peer_stable (g : Loans i) (load : LoadGrants watch i l)
    (h : Physical i.s i.exports i.api l.binder c l.writes trace xs schedule t) :
    PeerStable i l c trace xs schedule t := by
  have safe : ∀ w ∈ l.writes, Clock.Elsewhere (clockChild i.s) w.1 :=
    fun w m => (load.initial.safe w m).clock
  intro a away b
  exact ⟨Physical.peer g.entry.start.entry g.entry.start.clock h safe away b,
    Physical.prefix_peer g.entry.start.entry g.entry.start.clock h safe away b⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
