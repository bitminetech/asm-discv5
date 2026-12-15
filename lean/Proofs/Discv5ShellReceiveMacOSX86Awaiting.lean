import Proofs.Discv5ShellReceiveMacOSX86Security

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

def AtService (watch : Val → Prop) (i : Input) (l : Loader) (c : ClockReply) (tr : Trace) (op : Service) :=
  ∃ xs schedule t, Shielded watch i l c tr xs schedule t ∧ t.rip = i.exports op.symbol

def PauseData.services (watch : Val → Prop) (l : Loader) (tr : Trace) : Pause i c → Prop
  | .single .. | .pair .. => AtService watch i l c tr .poll
  | .singleSocket .. | .pairSocket .. | .selectedSocket .. => AtService watch i l c tr .receive
  | .registration .. => AtService watch i l c tr .armQueue ∧
      AtService watch i l c tr .cancellationState
  | .selected .. => AtService watch i l c tr .select ∧
      AtService watch i l c tr .cancellationState


theorem ReceiveEntry.service (e : ReceiveEntry i l)
    {clear : Val → Prop} {len : Nat} {trace : Trace}
    (h : Reached (protectedBytes i clear len) i l c trace op) :
    AtService (protectedBytes i clear len) i l c trace op := by
  obtain ⟨xs,schedule,t,run,pc⟩ := h
  exact ⟨xs,schedule,t,e.secure run,pc⟩

theorem ReceiveEntry.services (e : ReceiveEntry i l)
    {p : Pause i c} {trace : Trace} (h : p.reached p.watch l trace) :
    p.services p.watch l trace := by
  cases p with
  | registration | selected => exact ⟨e.service h.1,e.service h.2⟩
  | single | singleSocket | pair | pairSocket | selectedSocket => exact e.service h

/-- A blocking operation need not complete. In this case the caller
retains its loans and every installed cleanup handler remains callable. -/
def Awaiting (p : Pause i c) (l : Loader) :=
  ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api c tr v 164 ∧ p.ownership v ∧
    ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧ Ambient i.s v ∧ v.flags.df = false ∧
    p.unwind v ∧ p.arrival p.watch l tr ∧ p.services p.watch l tr

theorem ReceiveEntry.awaiting (e : ReceiveEntry i l)
    (p : Pause i c) (heap : p.heap (payloadWindow i)) : Awaiting p l := by
  obtain ⟨tr,v,path,measured,owner,clock,live,cleanup,ambient,df,arrive,reached⟩ :=
    pause_covered e.loans e.initial p heap
  exact ⟨tr,v,path,measured,owner,clock,live,ambient,df,
    pause_unwind e.loans e.initial.layout p v cleanup,arrive,e.services reached⟩

def RestoreSafe (r : Response i c) (l : Loader) (tr : Trace) :=
  ∀ due, waitPlan i.s c = .timer due → i.old = .enabled →
    RestoreArrival r.watch r l tr ∧ r.cancellation ∧
      AtService r.watch i l c tr .cancellationState

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
