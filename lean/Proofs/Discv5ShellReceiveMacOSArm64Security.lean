import Proofs.Discv5ShellReceiveMacOSArm64CallbackVerified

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

structure ReceiveEntry (i : Input) (l : Loader) : Prop where
  loans : Grants i
  initial : LoadGrants (payloadWindow i) i l
  exitPC : ExternalPC i.s.pc (i.s.readReg64 .lr)

variable {trace : Trace} {body : List Observation} {schedule : List Binding.Event}
    {clear : Address → Prop} {length : Nat}

/-- A change in private input and in the private bytes of any reply
preserves all three instruction traces and every observable byte. -/
def PrivateRun (watch : Address → Prop) (i : Input) (l : Loader) (samples : ClockSamples)
    (trace : Trace) (body : List Observation) (schedule : List Binding.Event) (t : State) :=
  ∀ hidden : Address → Prop, (∀ a, hidden a → watch a) →
    ∀ seed, Confined hidden seed → ∀ changed, Aligned (Binding.PublicEvent hidden) schedule changed →
      (∃ u, Physical i.s i.exports i.api l.binder samples (l.writes ++ seed) trace body changed u ∧
        ExternalPC i.s.pc u.pc ∧ PrivateDifference hidden t u) ∧
      ∀ other ys v, Physical i.s i.exports i.api l.binder samples (l.writes ++ seed) other ys changed v →
        ExternalPC i.s.pc v.pc →
        SameTrace trace other body ys ∧ PrivateDifference hidden t v ∧
        ∀ cost : List Observation → List Discv5.ShellNow.ARM64.System.Observation → List Observation → Nat,
          cost trace.start.entry trace.start.clock body = cost other.start.entry other.start.clock ys

def Shielded (watch : Address → Prop) (i : Input) (l : Loader) (samples : ClockSamples)
    (trace : Trace) (body : List Observation) (schedule : List Binding.Event) (t : State) :=
  AtBoundary watch i l samples trace body schedule t ∧ PrivateRun watch i l samples trace body schedule t

theorem ReceiveEntry.secure (e : ReceiveEntry i l)
    (h : AtBoundary (protectedBytes i clear length) i l samples trace body schedule t) :
    Shielded (protectedBytes i clear length) i l samples trace body schedule t := by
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

end Discv5.ShellReceive.MacOS.ARM64
