import Proofs.Discv5ShellReceiveMacOSX86Awaiting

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

/-- A single witness fixes the interaction, the call trace of the
linked artifact, and the event. Every execution with these replies and
a terminal PC has this result, including the memory frame. -/
structure Outcome (r : Response i c) (l : Loader) (tr : Trace)
    (xs : List Access) (schedule : List Binding.Event) (t : Cpu) (event : Event) : Prop where
  interaction : r.finish = .returned event
  reference : Completion i.req (waitPlan i.s c) c.value.toNat event
  expiry : event = .idle 0 → Expiry intelScale (deadlineValue i.s).toNat c.value.toNat c.value.toNat
  retained : Owns i.table i.req.socket
  resources : r.resources
  restore : RestoreSafe r l tr
  clock : ClockGranted i.s i.api i.rights tr.clock
  receipts : Receipts r l tr xs schedule t
  execution : Shielded r.watch i l c tr xs schedule t
  abi : ReturnABI i.s t
  memory : MemoryFrame r t
  image : EventImage i.s t event
  every : ∀ other ys v, Physical i.s i.exports i.api l.binder c l.writes other ys schedule v →
    ExternalPC i.s.rip v.rip →
    ReturnABI i.s v ∧ MemoryFrame r v ∧ EventImage i.s v event ∧
      other.entry.length + other.clock.length + ys.length ≤ 511

theorem ReceiveEntry.outcome (e : ReceiveEntry i l) (r : Response i c) (heap : r.heap) :
    ∃ tr xs schedule t event, Outcome r l tr xs schedule t event := by
  obtain ⟨tr,v,event,_,finish,final,res,_,measured,_,done,cancel⟩ :=
    complete_covered e.loans e.initial e.exitPC r heap
  obtain ⟨xs,schedule,t,run,receipts,abi,mem,img,every⟩ :=
    done.framed e.loans (e.initial.cover _ _) measured e.exitPC final.bound
  refine ⟨tr,xs,schedule,t,event,finish,final.reference,final.expiry,e.loans.socket,res,?_,
    final.clock,receipts,e.secure run,abi,mem,img,every⟩
  intro due mode enabled
  obtain ⟨arrival,release,reached⟩ := cancel due mode enabled
  exact ⟨arrival,release,e.service reached⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
