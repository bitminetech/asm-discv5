import Proofs.Discv5ShellReceiveMacOSArm64SingleArrival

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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

open Discv5.ShellReceive (Event received)
variable {req : ReceiveRequest}

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {trace : Trace} {actions : List Action}
    {poll : SocketPoll (samples.wait s)} {out : PollOutput}

def AtSinglePoll (watch : Address → Prop) (s : State) (exports : String → Address) (api : Address)
    (samples : ClockSamples) (l : Loader) (trace : Trace) (p : ProcessView) : Prop :=
  let c := context s exports p
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks u ys more tail native,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    AtWait s u samples ∧ (xs ++ ys ++ tail).length ≤ 74 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more (changeBytes j.writes u) checks ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) (changeBytes j.writes u) ∧
    native.pc = exports (NativeService.common .poll).symbol ∧
    request (.common .poll) native = pollRequest c.sp (samples.wait s) ∧
    pollRecord c ((s.mem.read64 (s.readReg64 .x0)).truncate 32) native.mem ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys ++ tail)
      (((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) ++ j.events c pollImport) native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ j.events c pollImport, SafeBoundary watch s.pc e)

theorem Execution.single_poll_physical
    (h : Execution s exports api samples trace actions t)
    (e : WaitLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (area : LoadArea watch (context s exports p)) (socket : SocketBytes watch s) (b : Buffers s p req)
    (single : samples.wait s = .immediate ∨ samples.wait s = .infinite)
    (wait : ABICompletion) :
    AtSinglePoll watch s exports api samples l trace p := by
  obtain ⟨w,dest,pre,len,pc,args,beginning,scaled,loaded⟩ := h.loaded_scale e layout last init area
  obtain ⟨u,j,checks,choice,header,active,space,target,access,fd,first⟩ :=
    single_decision e pre loaded area socket b
  obtain ⟨ys,more,bound,cert,path⟩ := first.attach scaled
  obtain ⟨tail,native,n,enter,arg,data,run,tailSafe,bindSafe⟩ :=
    single_arrival active target single space.record first.loaded area access wait
  rw [fd] at data
  have binder : j.binder = l.binder := choice.binder
  rw [binder] at run
  exact ⟨w,dest,j,checks,u,ys,more,tail,native,pre,choice,header,
    by simp only [List.length_append];omega,pc,args,beginning,scaled,cert,path,enter,arg,data,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
