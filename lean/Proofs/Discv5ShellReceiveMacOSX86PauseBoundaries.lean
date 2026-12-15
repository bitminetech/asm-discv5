import Proofs.Discv5ShellReceiveMacOSX86LoadedReturn
import Proofs.Discv5ShellReceiveMacOSX86PausedLoaded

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

def Reached (i : Input) (l : Loader) (c : ClockReply) (tr : Trace) (op : Service) :=
  ∃ xs schedule t, AtBoundary i l c tr xs schedule t ∧ t.rip = i.exports op.symbol

def PauseData.reached (l : Loader) (tr : Trace) : Pause i c → Prop
  | .single .. | .pair .. => Reached i l c tr .poll
  | .singleSocket .. | .pairSocket .. | .selectedSocket .. => Reached i l c tr .receive
  | .registration .. => Reached i l c tr .armQueue ∧
      Reached i l c tr .cancellationState
  | .selected .. => Reached i l c tr .select ∧
      Reached i l c tr .cancellationState

variable {trace : Trace}

theorem reached_export {op : Service} (g : Loans i) (load : LoadGrants i l)
    {ys events} (path : Physical i.s i.exports i.api l.binder c l.writes trace ys events t)
    (pc : t.rip = i.exports op.symbol)
    (front : trace.length ≤ 228) (len : ys.length ≤ 283) :
    Reached i l c trace op :=
  ⟨ys,events,t,at_boundary g load path (by rw [pc];exact load.layout op) front len,pc⟩

theorem pause_boundaries (g : Loans i) (load : LoadGrants i l) (p : Pause i c)
    (front : trace.length ≤ 228) (arrive : p.arrival l trace) :
    p.reached l trace := by
  cases p with
  | single =>
    obtain ⟨_,_,_,_,_,len,pc,_,_,path⟩ := arrive
    exact reached_export (op := .poll) g load path pc front (Nat.le_trans len (by decide))
  | singleSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,len,_,_,pc,_,_,path⟩ := arrive
    exact reached_export (op := .receive) g load path pc front (Nat.le_trans len (by decide))
  | registration =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,pc,_,_,_,path⟩ := wait
      exact reached_export (op := .armQueue) g load path pc front (Nat.le_trans len (by decide))
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,pc,_,_,_,path⟩ := enable
      exact reached_export (op := .cancellationState) g load path pc front (Nat.le_trans len (by decide))
  | pair =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,pc,_,_,_,path⟩ := arrive
    exact reached_export (op := .poll) g load path pc front (Nat.le_trans len (by decide))
  | pairSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,pc,_,_,path⟩ := arrive
    exact reached_export (op := .receive) g load path pc front (Nat.le_trans len (by decide))
  | selected =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,pc,_,_,_,_,path⟩ := wait
      exact reached_export (op := .select) g load path pc front (Nat.le_trans len (by decide))
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,len,_,_,pc,_,_,_,_,path⟩ := enable
      exact reached_export (op := .cancellationState) g load path pc front (Nat.le_trans len (by decide))
  | selectedSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,pc,_,_,path⟩ := arrive
    exact reached_export (op := .receive) g load path pc front (Nat.le_trans len (by decide))

theorem restore_boundary (g : Loans i) (load : LoadGrants i l) {r : Response i c}
    (front : trace.length ≤ 228) (arrive : RestoreArrival r l trace) :
    Reached i l c trace .cancellationState := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,path,pc,_⟩ := arrive
  exact reached_export g load path pc front len

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
