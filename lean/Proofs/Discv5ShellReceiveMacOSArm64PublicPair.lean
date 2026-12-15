import Proofs.Discv5ShellReceiveMacOSArm64PublicTrace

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

variable {watch hidden : Address → Prop} {trace other : Trace}
    {events changed : List Binding.Event} {xs ys : List Observation} {u : State}

/-- Two schedules have a common public view when changing private
reply bytes brings them to the same sequence of boundary actions. -/
def PublicSchedule (hidden : Address → Prop) (left right : List Binding.Event) :=
  ∃ common, Aligned (Binding.PublicEvent hidden) left common ∧
    Aligned (Binding.PublicEvent hidden) right common

def PublicState (hidden : Address → Prop) (a b : State) :=
  (∃ common, PrivateDifference hidden a common ∧ PrivateDifference hidden b common) ∧
    ∀ p, ¬ hidden p → a.mem.cells p = b.mem.cells p

def SameTrace (left right : Trace) (xs ys : List Observation) :=
  left.start.entry = right.start.entry ∧ left.start.clock = right.start.clock ∧ xs = ys

/-- A cost model may distinguish every instruction and address of the
entry, checked clock and body. OS waiting time is external. -/
theorem SameTrace.timing (h : SameTrace trace other xs ys)
    (cost : List Observation → (List Discv5.ShellNow.ARM64.System.Observation) → List Observation → Nat) :
    cost trace.start.entry trace.start.clock xs = cost other.start.entry other.start.clock ys := by
  rw [h.1,h.2.1,h.2.2]

theorem AtBoundary.public_pair
    (left : AtBoundary watch i l samples trace xs events t)
    (right : AtBoundary watch i l samples other ys changed u)
    (g : Grants i) (load : LoadGrants watch i l)
    (subset : ∀ a, hidden a → watch a)
    (same : PublicSchedule hidden events changed) :
    SameTrace trace other xs ys ∧ PublicState hidden t u := by
  obtain ⟨_,x,y⟩ := same
  have empty : Confined hidden [] := fun _ m => nomatch m
  obtain ⟨a,run,stopA,safeA⟩ := left.simulate g load empty subset x
  obtain ⟨b,path,stopB,safeB⟩ := right.simulate g load empty subset y
  obtain ⟨first,second,body,rfl⟩ :=
    run.unique g.entry.wait load.binder load.layout path stopA stopB
  exact ⟨⟨first,second,body⟩,⟨_,safeA,safeB⟩,
    fun p hp => (safeA.2 p hp).symm.trans (safeB.2 p hp)⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
