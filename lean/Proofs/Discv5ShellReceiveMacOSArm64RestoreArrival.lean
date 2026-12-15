import Proofs.Discv5ShellReceiveMacOSArm64Delivered

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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

/-- End the execution at the export with cancellation still disabled.
No restoration reply or subsequent datagram access belongs to this prefix. -/
def RestoreArrival (watch : BitVec 64 → Prop) (r : Response i samples) (l : Loader) (trace : Trace) :=
  let s := i.s
  let exports := i.exports
  let api := i.api
  let c := context s exports i.process
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks pre abi post lead first u stub resolve v,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    r.contracts checks = pre ++ restoreCheck c i.old abi :: post ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
      (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      lead first u pre ∧
    (resolve = [] ∨ ∃ b, resolve = [.inr b]) ∧
    Binding.Run s.pc (s.readReg64 .lr) l.binder exports u stub resolve v ∧
    (xs ++ lead ++ stub).length ≤ 426 ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ lead ++ stub)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ first ++ resolve) v ∧
    v.pc = exports (NativeService.common .cancellationState).symbol ∧
    request (.common .cancellationState) v = .common (.cancelState (cancelWord i.old) 0) ∧
    v.sp = c.sp ∧ Discv5.ShellEndpoint.ARM64.continuation v = sitePC c.base 158 ∧
    (∀ o ∈ stub, SafeAccess watch o) ∧ (∀ e ∈ resolve, SafeBoundary watch s.pc e)

theorem Delivered.restore {trace : Trace} {event : Event} {r : Response i samples}
    (done : Delivered watch r l trace event) (load : LoadGrants watch i l)
    (mode : samples.wait i.s = .timer due) : RestoreArrival watch r l trace := by
  obtain ⟨w,dest,j,checks,_,_,_,before,choice,_,_,len,pc,args,beginning,start,cert,_⟩ := done
  obtain ⟨pre,abi,post,split⟩ := r.restore_split mode checks
  unfold restoreCheck at split
  obtain ⟨lead,first,mid,stub,resolve,v,_,_,_,_,_,_,checked,one,dispatch,n,path,
    enter,arg,stack,link,_,_,_,reads,actions⟩ := start.native_cut load.binder load.layout cert split
  exact ⟨w,dest,j,checks,pre,abi,post,lead,first,mid,stub,resolve,v,
    before,choice,pc,args,beginning,start,split,checked,one,dispatch,Nat.le_trans n len,
    path,enter,arg,stack,link,reads,actions⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
