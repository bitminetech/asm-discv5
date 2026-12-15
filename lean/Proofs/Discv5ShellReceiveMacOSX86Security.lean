import Proofs.Discv5ShellReceiveMacOSX86CallbackVerified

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

open Discv5.ShellReceive.X86_64.Linux (EventImage)

structure ReceiveEntry (i : Input) (l : Loader) : Prop where
  loans : Loans i
  initial : LoadGrants (payloadWindow i) i l
  exitPC : ExternalPC i.s.rip (continuation i.s)

variable {trace : Trace} {body : List Access} {schedule : List Binding.Event}
    {clear : Val → Prop} {length : Nat}

/-- A change in private input and in the private bytes of any reply
preserves all three instruction traces and every observable byte. -/
def PrivateRun (watch : Val → Prop) (i : Input) (l : Loader) (c : ClockReply)
    (trace : Trace) (body : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  ∀ hidden : Val → Prop, (∀ a, hidden a → watch a) →
    ∀ seed, Confined hidden seed → ∀ changed, Aligned (Binding.PublicEvent hidden) schedule changed →
      (∃ u, Physical i.s i.exports i.api l.binder c (l.writes ++ seed) trace body changed u ∧
        ExternalPC i.s.rip u.rip ∧ PrivateDifference hidden t u) ∧
      ∀ other ys v, Physical i.s i.exports i.api l.binder c (l.writes ++ seed) other ys changed v →
        ExternalPC i.s.rip v.rip →
        SameTrace trace other body ys ∧ PrivateDifference hidden t v ∧
        ∀ cost : List Access → Clock.Trace → List Access → Nat,
          cost trace.entry trace.clock body = cost other.entry other.clock ys

def Shielded (watch : Val → Prop) (i : Input) (l : Loader) (c : ClockReply)
    (trace : Trace) (body : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  AtBoundary watch i l c trace body schedule t ∧ PrivateRun watch i l c trace body schedule t

theorem ReceiveEntry.secure (e : ReceiveEntry i l)
    (h : AtBoundary (protectedBytes i clear length) i l c trace body schedule t) :
    Shielded (protectedBytes i clear length) i l c trace body schedule t := by
  refine ⟨h,?_⟩
  intro hidden subset seed input changed same
  have load := e.initial.cover clear length
  refine ⟨h.simulate e.loans load input subset same,?_⟩
  intro other ys v run last
  obtain ⟨a,b,d,privateBytes⟩ := h.public_trace e.loans load input subset same run last
  have equal : SameTrace trace other body ys := ⟨a,b,d⟩
  exact ⟨equal,privateBytes,equal.timing⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
