import Proofs.Discv5ShellReceiveMacOSX86Delivered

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

/-- End the execution at the export with cancellation still disabled.
No restoration reply or subsequent datagram access belongs to this prefix. -/
def RestoreArrival (watch : BitVec 64 → Prop) (r : Response i c) (l : Loader) (trace : Trace) :=
  let s := i.s
  let exports := i.exports
  let api := i.api
  ∃ u pre abi post lead first w stub resolve v,
    Decision s exports c u ∧
    Physical s exports api l.binder c l.writes trace (guardTrace s) [] (changeBytes l.writes u) ∧
    r.contracts = pre ++ restoreCheck s i.process 640 i.old abi :: post ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
      (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) lead first w pre ∧
    (resolve = [] ∨ ∃ b, resolve = [.inr b]) ∧
    Binding.Run s.rip (continuation s) l.binder exports w stub resolve v ∧
    (guardTrace s ++ lead ++ stub).length ≤ 283 ∧
    Physical s exports api l.binder c l.writes trace (guardTrace s ++ lead ++ stub)
      (first ++ resolve) v ∧
    v.rip = exports Service.cancellationState.symbol ∧
    request .cancellationState v = .cancelState (cancelWord i.old) 0 ∧
    v.regs.rsp = sp s-8 ∧ Discv5.ShellEndpoint.X86_64.continuation v = s.rip + 654 ∧
    (∀ o ∈ stub, SafeAccess watch o) ∧ (∀ e ∈ resolve, SafeBoundary watch s.rip e)

theorem Delivered.restore {trace : Trace} {event : Event} {r : Response i c}
    (done : Delivered watch r l trace event) (load : LoadGrants watch i l)
    (mode : waitPlan i.s c = .timer due) : RestoreArrival watch r l trace := by
  obtain ⟨u,_,_,_,decision,start,_,_,len,cert,_⟩ := done
  obtain ⟨pre,abi,post,split⟩ := r.restore_split mode
  unfold restoreCheck at split
  obtain ⟨lead,first,mid,stub,resolve,v,_,_,_,_,_,_,checked,one,dispatch,n,path,
    enter,arg,stack,link,_,_,_,reads,actions⟩ := start.native_cut load.binder load.layout cert split
  exact ⟨u,pre,abi,post,lead,first,mid,stub,resolve,v,
    decision,start,split,checked,one,dispatch,Nat.le_trans n len,
    by simpa only [List.nil_append] using path,enter,arg,stack,link,reads,actions⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
