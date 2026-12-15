import Proofs.Discv5ShellReceiveMacOSArm64RegistrationArrival
import Proofs.Discv5ShellReceiveMacOSArm64Interrupted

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

open Discv5.ShellReceive (DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {due : Nat} {req : ReceiveRequest} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration samples.origin due}
    {poll : PairPollResult due samples.origin} {u : State} {start : StartTrace}


variable {trace : Trace} {actions : List Action}

open Discv5.ShellReceive.MacOSQueue (Ownership)

def AtRegisterCall (watch : Address → Prop) (s : State) (exports : String → Address) (api : Address)
    (samples : ClockSamples) (l : Loader) (trace : Trace) (p : ProcessView)
    (req : ReceiveRequest) (table : DescriptorTable) (q : Queue) (old : CancelState)
    (r : QueueOutput) (due : Nat) (abi : SetupABI) : Prop :=
  let c := context s exports p
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks z ys more tail native,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    (z.readReg64 (.gpr 24)).toNat = due ∧ OwnsQueue old table q ∧
    Owns (reserve table q) req.socket ∧
    (old = .enabled → Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩) ∧
    (xs ++ ys ++ tail).length ≤ 146 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more (changeBytes (j.setup c).writes z) (checks ++ setupChecks c old abi r) ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) (changeBytes (j.setup c).writes z) ∧
    native.pc = exports (NativeService.common .armQueue).symbol ∧
    request (.common .armQueue) native = timerRequest c (timerFD q) ∧
    native.mem = Binding.overlay ((j.setup c).advance c Service.installTimer.image).writes
      (timerRecord z.mem c.sp (z.readReg64 (.gpr 24))) ∧
    CleanupReady c native.mem q 0 ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys ++ tail)
      (((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) ++ (j.setup c).events c Service.installTimer.image)
      native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ (j.setup c).events c Service.installTimer.image, SafeBoundary watch s.pc e)

theorem Execution.registration_physical (h : Execution s exports api samples trace actions t)
    (e : TimerLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due)
    (head : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : SetupABI) (install : ABICompletion) (opened : r.opened q)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p)) :
    AtRegisterCall watch s exports api samples l trace p req table q old r due abi := by
  obtain ⟨w,dest,pre,len,pc,args,beginning,scaled,loaded⟩ := h.loaded_scale e.wait layout last init area
  obtain ⟨start,u,front,_,entry⟩ := timer_start e mode
  obtain ⟨j,checks,choice,first⟩ := decision_stage front pre entry.active loaded area
  let ctx := context s exports p
  obtain ⟨thread,_⟩ := head.keep entry.atWait
  have writable := ((wait_changes p entry.atWait).writable _ _).trans e.wait.frame
  obtain ⟨lead,v,run,n,state,stage⟩ := setup_stage e.area entry.active entry.site entry.read
    writable thread old abi r opened first.loaded area handler
  have setup : Setup s api exports p samples due old abi r ⟨start,lead⟩ u v :=
    ⟨front,entry,run,state⟩
  have space := setup.release head opened frame
  obtain ⟨ys,more,bound,cert,path⟩ := (first.append stage).attach scaled
  obtain ⟨tail,native,m,enter,arg,mem,support,steps,tailSafe,bindSafe⟩ :=
    registration_arrival e.area ⟨state.active,state.pc,state.access⟩ space.close.queue stage.loaded area install
  rw [space.fd] at arg
  have effect := record_work ctx v.mem (v.readReg64 (.gpr 24))
  have clean := (space.preserve e.area effect).handler ((setup.record frame).work e.area effect)
    head.handler (effect.readable _ _ (setup.read head.area.readable))
  have binder : (j.setup ctx).binder = l.binder := choice.binder
  rw [binder] at steps
  refine ⟨w,dest,j,checks,v,ys,more,tail,native,pre,choice,by rw [state.tick];exact entry.tick,
    owns_queue old fresh,reserve_preserves_socket table q req.socket fresh owner,
    fun enabled => Lifetime.cancel_before_arm enabled fresh,by simp only [List.length_append];omega,
    pc,args,beginning,scaled,cert,path,enter,arg,mem,?_,path.append steps,tailSafe,bindSafe⟩
  rw [mem]
  exact (clean.edited area handler support).ready e.area state.active.slide space.tls

end Timer

end Discv5.ShellReceive.MacOS.ARM64
