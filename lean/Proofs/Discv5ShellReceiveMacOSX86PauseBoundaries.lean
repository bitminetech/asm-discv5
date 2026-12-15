import Proofs.Discv5ShellReceiveMacOSX86LoadedReturn
import Proofs.Discv5ShellReceiveMacOSX86PausedLoaded

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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

def Reached (watch : Val → Prop) (i : Input) (l : Loader) (c : ClockReply) (tr : Trace) (op : Service) :=
  ∃ xs schedule t, AtBoundary watch i l c tr xs schedule t ∧ t.rip = i.exports op.symbol

def PauseData.reached (watch : Val → Prop) (l : Loader) (tr : Trace) : Pause i c → Prop
  | .single .. | .pair .. => Reached watch i l c tr .poll
  | .singleSocket .. | .pairSocket .. | .selectedSocket .. => Reached watch i l c tr .receive
  | .registration .. => Reached watch i l c tr .armQueue ∧
      Reached watch i l c tr .cancellationState
  | .selected .. => Reached watch i l c tr .select ∧
      Reached watch i l c tr .cancellationState

variable {trace : Trace}

theorem reached_export {op : Service} (g : Loans i) (load : LoadGrants watch i l)
    {ys events} (path : Physical i.s i.exports i.api l.binder c l.writes trace ys events t)
    (pc : t.rip = i.exports op.symbol)
    (front : trace.length ≤ 228) (len : ys.length ≤ 283)
    (safe : ProtectedTrace watch i trace ys events) :
    Reached watch i l c trace op :=
  ⟨ys,events,t,at_boundary g load path (by rw [pc];exact load.layout op) front len safe,pc⟩

theorem pause_boundaries (g : Loans i) (load : LoadGrants watch i l) (p : Pause i c)
    {limit : Nat} {result : Cpu}
    (measured : Measured i.s i.exports i.api c trace result limit)
    (front : trace.length ≤ 228) (arrive : p.arrival watch l trace) :
    p.reached watch l trace := by
  cases p with
  | single =>
    obtain ⟨_,_,_,_,_,len,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := .poll) g load path pc front (Nat.le_trans len (by decide))
      ((protected_start g load measured).extend reads calls)
  | singleSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,len,cert,_,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := .receive) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
  | registration =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,len,cert,_,pc,_,_,_,path,reads,calls⟩ := wait
      exact reached_export (op := .armQueue) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,len,cert,_,pc,_,_,_,path,reads,calls⟩ := enable
      exact reached_export (op := .cancellationState) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
  | pair =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,len,cert,_,pc,_,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := .poll) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
  | pairSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_,len,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := .receive) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
  | selected =>
    obtain ⟨wait,enable⟩ := arrive
    constructor
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,len,cert,_,pc,_,_,_,_,path,reads,calls⟩ := wait
      exact reached_export (op := .select) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,len,cert,_,pc,_,_,_,_,path,reads,calls⟩ := enable
      exact reached_export (op := .cancellationState) g load path pc front (Nat.le_trans len (by decide))
        (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)
  | selectedSocket =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_,len,pc,_,_,path,reads,calls⟩ := arrive
    exact reached_export (op := .receive) g load path pc front (Nat.le_trans len (by decide))
      (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)

theorem restore_boundary (g : Loans i) (load : LoadGrants watch i l) {r : Response i c}
    {limit : Nat} {result : Cpu}
    (measured : Measured i.s i.exports i.api c trace result limit)
    (front : trace.length ≤ 228) (arrive : RestoreArrival watch r l trace) :
    Reached watch i l c trace .cancellationState := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_,_,len,path,pc,_,_,_,reads,calls⟩ := arrive
  exact reached_export g load path pc front len
    (((protected_start g load measured).extend cert.readsWrites cert.effects).extend reads calls)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
