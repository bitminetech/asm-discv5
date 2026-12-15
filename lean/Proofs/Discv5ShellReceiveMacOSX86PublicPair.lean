import Proofs.Discv5ShellReceiveMacOSX86PublicTrace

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

variable {watch hidden : Val → Prop} {trace other : Trace}
    {events changed : List Binding.Event}

/-- Two schedules have a common public view when changing private
reply bytes brings them to the same sequence of boundary actions. -/
def PublicSchedule (hidden : Val → Prop) (left right : List Binding.Event) :=
  ∃ common, Aligned (Binding.PublicEvent hidden) left common ∧
    Aligned (Binding.PublicEvent hidden) right common

def PublicState (hidden : Val → Prop) (a b : Cpu) :=
  (∃ common, PrivateDifference hidden a common ∧ PrivateDifference hidden b common) ∧
    ∀ p, ¬ hidden p → a.mem.read p = b.mem.read p

def SameTrace (left right : Trace) (xs ys : List Access) :=
  left.entry = right.entry ∧ left.clock = right.clock ∧ xs = ys

/-- A cost model may distinguish every instruction and address of the
entry, checked clock and body. OS waiting time is external. -/
theorem SameTrace.timing (h : SameTrace trace other xs ys)
    (cost : List Access → Clock.Trace → List Access → Nat) :
    cost trace.entry trace.clock xs = cost other.entry other.clock ys := by
  rw [h.1,h.2.1,h.2.2]

theorem AtBoundary.public_pair
    (left : AtBoundary watch i l c trace xs events t)
    (right : AtBoundary watch i l c other ys changed u)
    (g : Loans i) (load : LoadGrants watch i l)
    (subset : ∀ a, hidden a → watch a)
    (same : PublicSchedule hidden events changed) :
    SameTrace trace other xs ys ∧ PublicState hidden t u := by
  obtain ⟨_,x,y⟩ := same
  have empty : Confined hidden [] := fun _ m => nomatch m
  obtain ⟨a,run,stopA,safeA⟩ := left.simulate g load empty subset x
  obtain ⟨b,path,stopB,safeB⟩ := right.simulate g load empty subset y
  obtain ⟨first,second,body,rfl⟩ :=
    run.unique g.entry.start.entry load.binder load.layout path stopA stopB
  exact ⟨⟨first,second,body⟩,⟨_,safeA,safeB⟩,
    fun p hp => (safeA.2 p hp).symm.trans (safeB.2 p hp)⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
