import Proofs.Discv5ShellReceiveMacOSArm64Security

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

def AtService (watch : Address → Prop) (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace) (op : NativeService) :=
  ∃ xs schedule t, Shielded watch i l samples tr xs schedule t ∧ t.pc = i.exports op.symbol

def PauseData.services (watch : Address → Prop) (l : Loader) (tr : Trace) : Pause i samples → Prop
  | .single .. | .pair .. => AtService watch i l samples tr (.common .poll)
  | .singleSocket .. | .pairSocket .. | .selectedSocket .. => AtService watch i l samples tr (.common .receive)
  | .registration .. => AtService watch i l samples tr (.common .armQueue) ∧
      AtService watch i l samples tr (.common .cancellationState)
  | .selected .. => AtService watch i l samples tr (.common .select) ∧
      AtService watch i l samples tr (.common .cancellationState)


theorem ReceiveEntry.service (e : ReceiveEntry i l)
    {clear : Address → Prop} {len : Nat} {trace : Trace}
    (h : Reached (protectedBytes i clear len) i l samples trace op) :
    AtService (protectedBytes i clear len) i l samples trace op := by
  obtain ⟨xs,schedule,t,run,pc⟩ := h
  exact ⟨xs,schedule,t,e.secure run,pc⟩

theorem ReceiveEntry.services (e : ReceiveEntry i l)
    {p : Pause i samples} {trace : Trace} (h : p.reached p.watch l trace) :
    p.services p.watch l trace := by
  cases p with
  | registration | selected => exact ⟨e.service h.1,e.service h.2⟩
  | single | singleSocket | pair | pairSocket | selectedSocket => exact e.service h

/-- A blocking operation need not complete. In this case the caller
retains its loans and every installed cleanup handler remains callable. -/
def Awaiting (p : Pause i samples) (l : Loader) :=
  ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api samples tr v 240 ∧ p.ownership v ∧
    StartSafe i.s i.api tr.start v ∧
    p.unwind v ∧ p.arrival p.watch l tr ∧ p.services p.watch l tr

theorem ReceiveEntry.awaiting (e : ReceiveEntry i l)
    (p : Pause i samples) (heap : p.heap (payloadWindow i)) : Awaiting p l := by
  obtain ⟨tr,v,path,measured,owner,safe,arrive,reached⟩ :=
    pause_covered e.loans e.initial p heap
  exact ⟨tr,v,path,measured,owner,safe,
    pause_unwind e.loans e.initial.layout p v owner,arrive,e.services reached⟩

def RestoreSafe (r : Response i samples) (l : Loader) (tr : Trace) :=
  ∀ due, samples.wait i.s = .timer due → i.old = .enabled →
    RestoreArrival r.watch r l tr ∧ r.cancellation ∧
      AtService r.watch i l samples tr (.common .cancellationState)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
