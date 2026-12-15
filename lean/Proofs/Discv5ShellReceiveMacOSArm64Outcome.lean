import Proofs.Discv5ShellReceiveMacOSArm64Awaiting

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

/-- A single witness fixes the interaction, the call trace of the
linked artifact, and the event. Every execution with these replies and
a terminal PC has this result, including the memory frame. -/
structure Outcome (r : Response i samples) (l : Loader) (tr : Trace)
    (xs : List Observation) (schedule : List Binding.Event) (t : State) (event : Event) : Prop where
  interaction : r.finish = .returned event
  reference : Completion i.req (samples.wait i.s) samples.origin event
  expiry : event = .idle 0 → Expiry samples.params.scale (deadline i.s).toNat samples.before samples.origin
  retained : Owns i.table i.req.socket
  resources : r.resources
  restore : RestoreSafe r l tr
  start : ∃ v, StartSafe i.s i.api tr.start v
  receipts : Receipts r l tr xs schedule t
  execution : Shielded r.watch i l samples tr xs schedule t
  abi : ReturnABI i.s t
  memory : MemoryFrame r t
  image : EventImage t.mem (i.s.readReg64 .x2) event
  every : ∀ other ys v, Physical i.s i.exports i.api l.binder samples l.writes other ys schedule v →
    ExternalPC i.s.pc v.pc →
    ReturnABI i.s v ∧ MemoryFrame r v ∧ EventImage v.mem (i.s.readReg64 .x2) event ∧
      other.start.entry.length + other.start.clock.length + ys.length ≤ 744

theorem ReceiveEntry.outcome (e : ReceiveEntry i l) (r : Response i samples) (heap : r.heap) :
    ∃ tr xs schedule t event, Outcome r l tr xs schedule t event := by
  obtain ⟨tr,v,event,_,finish,final,res,_,safe,measured,_,done,cancel⟩ :=
    complete_covered e.loans e.initial e.exitPC r heap
  obtain ⟨xs,schedule,t,run,receipts,abi,mem,img,every⟩ :=
    done.framed e.loans (e.initial.cover _ _) measured e.exitPC final.bound
  refine ⟨tr,xs,schedule,t,event,finish,final.reference,final.expiry,e.loans.socket,res,?_,
    ⟨v,safe⟩,receipts,e.secure run,abi,mem,img,every⟩
  intro due mode enabled
  obtain ⟨arrival,release,reached⟩ := cancel due mode enabled
  exact ⟨arrival,release,e.service reached⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
