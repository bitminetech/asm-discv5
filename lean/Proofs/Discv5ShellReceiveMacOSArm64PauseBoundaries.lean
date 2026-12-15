import Proofs.Discv5ShellReceiveMacOSArm64LoadedReturn
import Proofs.Discv5ShellReceiveMacOSArm64PausedLoaded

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

def Reached (i : Input) (l : Loader) (samples : ClockSamples) (tr : Trace) (op : NativeService) :=
  ∃ xs schedule t, AtBoundary i l samples tr xs schedule t ∧ t.pc = i.exports op.symbol

def PauseData.reached (l : Loader) (tr : Trace) : Pause i samples → Prop
  | .single .. | .pair .. => Reached i l samples tr (.common .poll)
  | .singleSocket .. | .pairSocket .. | .selectedSocket .. => Reached i l samples tr (.common .receive)
  | .registration .. => Reached i l samples tr (.common .armQueue) ∧
      Reached i l samples tr (.common .cancellationState)
  | .selected .. => Reached i l samples tr (.common .select) ∧
      Reached i l samples tr (.common .cancellationState)

variable {trace : Trace}

theorem reached_export {op : NativeService} (g : Grants i) (load : LoadGrants i l)
    {ys events} (path : Physical i.s i.exports i.api l.binder samples l.writes trace ys events t)
    (pc : t.pc = i.exports op.symbol)
    (front : trace.length ≤ 318) (len : ys.length ≤ 426) :
    Reached i l samples trace op :=
  ⟨ys,events,t,at_boundary g load path (by rw [pc];exact load.layout op) front len,pc⟩

theorem pause_boundaries (g : Grants i) (load : LoadGrants i l) (p : Pause i samples)
    (front : trace.length ≤ 318) (arrive : p.arrival l trace) :
    p.reached l trace := by
  cases p with
  | single =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,path⟩ := arrive
    exact reached_export (op := (.common .poll)) g load path pc front (Nat.le_trans len (by decide))
  | singleSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,path⟩ := arrive
    exact reached_export (op := (.common .receive)) g load path pc front (Nat.le_trans len (by decide))
  | registration =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,_,path⟩ := wait
      exact reached_export (op := (.common .armQueue)) g load path pc front (Nat.le_trans len (by decide))
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,path⟩ := enable
      exact reached_export (op := (.common .cancellationState)) g load path pc front (Nat.le_trans len (by decide))
  | pair =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,_,_,path⟩ := arrive
    exact reached_export (op := (.common .poll)) g load path pc front (Nat.le_trans len (by decide))
  | pairSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,pc,_,_,path⟩ := arrive
    exact reached_export (op := (.common .receive)) g load path pc front (Nat.le_trans len (by decide))
  | selected =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,_,_,_,path⟩ := wait
      exact reached_export (op := (.common .select)) g load path pc front (Nat.le_trans len (by decide))
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,_,_,_,_,pc,_,_,_,_,_,path⟩ := enable
      exact reached_export (op := (.common .cancellationState)) g load path pc front (Nat.le_trans len (by decide))
  | selectedSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,pc,_,_,path⟩ := arrive
    exact reached_export (op := (.common .receive)) g load path pc front (Nat.le_trans len (by decide))

theorem restore_boundary (g : Grants i) (load : LoadGrants i l) {r : Response i samples}
    (front : trace.length ≤ 318) (arrive : RestoreArrival r l trace) :
    Reached i l samples trace (.common .cancellationState) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,path,pc,_⟩ := arrive
  exact reached_export g load path pc front len

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
