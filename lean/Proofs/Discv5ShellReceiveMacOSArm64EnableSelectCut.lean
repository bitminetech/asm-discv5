import Proofs.Discv5ShellReceiveMacOSArm64EnableArrival
import Proofs.Discv5ShellReceiveMacOSArm64SelectCut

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

def AtBitmapEnable (watch : Address → Prop) (s : State) (exports : String → Address) (api : Address)
    (samples : ClockSamples) (l : Loader) (trace : Trace) (p : ProcessView)
    (req : ReceiveRequest) (table : DescriptorTable) (q : Queue) (due : Nat)
    (f : Fallback samples due q) (bitmap : Address) : Prop :=
  let c := context s exports p
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  let x := readFD req
  let y := timerFD q
  ∃ w dest j checks z ys more tail native,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
    f.reg.timer.Due due ∧ f.reg.timer.ActivationValid samples.origin ∧
    (f.old = .enabled → Ownership f.old ⟨.armed q due,reserve table q,f.old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩) ∧
    (xs ++ ys ++ tail).length ≤ 238 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more (changeBytes ((j.polled c).allocating c).writes z)
      ((checks ++ pollChecks c f.old f.abi f.opened f.reg f.result f.wait f.output) ++
        setAllocationChecks c f.old f.choice.choice bitmap x y) ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) (changeBytes ((j.polled c).allocating c).writes z) ∧
    native.pc = exports (NativeService.common .cancellationState).symbol ∧
    request (.common .cancellationState) native = .common (.cancelState (cancelWord f.old) 0) ∧
    SetImage native.mem bitmap x.toNat y.toNat ∧ SetSpace c native.mem bitmap x y ∧
    (∃ size, PairBounds x y size) ∧ CleanupReady c native.mem q bitmap ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys ++ tail)
      (((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) ++
          ((j.polled c).allocating c).events c Service.enableSelect.image) native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ ((j.polled c).allocating c).events c Service.enableSelect.image, SafeBoundary watch s.pc e)

theorem Execution.enable_select_physical {bitmap : Address}
    (h : Execution s exports api samples trace actions t)
    (e : SelectLoans s api exports p req table q bitmap)
    (layout : ExportLayout s.pc exports) (last : ExternalPC s.pc t.pc)
    (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due) (f : Fallback samples due q)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : SocketBytes watch s) (heap : BitmapArea watch (context s exports p) bitmap (readFD req) (timerFD q)) :
    AtBitmapEnable watch s exports api samples l trace p req table q due f bitmap := by
  obtain ⟨w,dest,j,checks,v,ys,more,pre,guard,⟨start,run⟩,saved,active,grant,memory,route,clear,
    resource,retained,time,valid,loaded,len,pc,args,beginning,scaled,cert,path⟩ :=
    h.poll_physical e.entry layout last init mode e.layout e.frame e.buffers e.apart e.fresh e.owner
      f.old f.abi f.valid f.result f.receipt f.wait f.output area handler socket
  let ctx := context s exports p
  obtain ⟨size,live⟩ := e.capacity
  have bounds := pair_bounds e.fresh e.owner live
  have read := memory.effect.readable _ _ (canRead_slice _ _ 200 4 _ (by decide) e.frame)
  have write := (memory.effect.writable _ _).trans e.entry.wait.frame
  have access := e.allocation.keep memory.effect
  obtain ⟨_,z,_,_,atCall,stage⟩ := set_run_stage e.entry.area ⟨active,route.1,write⟩ access
    (run.socket_fd e.buffers) grant.fd read grant.close.queue f.old f.choice.choice loaded area heap
  obtain ⟨mid,es,m,steps⟩ := stage.path
  have binder : (j.polled ctx).binder = l.binder := guard.binder
  rw [binder] at steps
  have total := path.append steps.run
  rw [List.append_assoc,List.append_assoc] at total
  have savedMode : SavedMode ctx z f.old := ⟨atCall.delta.readable _ _ grant.readable,
    (set_frame32 e.entry.area access atCall.delta 224 (by decide)).trans grant.mode⟩
  obtain ⟨_,_,_,act,site,frame,arguments,_⟩ := enable_setup atCall.live savedMode atCall.site
  have lead := select_enable_lead atCall.live savedMode atCall.site stage.loaded area
  obtain ⟨tail,native,n,enter,arg,mem,arrive,tailSafe,bindSafe⟩ :=
    lead.arrive area act site Service.enableSelect arguments f.choice.enable
  rw [frame.memory] at mem
  have support := stage.loaded.support_after Service.enableSelect
  have data := atCall.image.edited heap support
  have space := (access.keep atCall.delta).keep (loader_changes support _)
  rw [← mem] at data space
  have bound : ((j.polled ctx).allocating ctx).binder = l.binder := guard.binder
  rw [bound] at arrive
  have prepared : AfterSelect ctx v z bitmap (readFD req) (timerFD q) :=
    ⟨atCall.live,atCall.kept,set_saved e.entry.area active atCall.live access atCall.delta,
      atCall.pointer,atCall.delta,atCall.err⟩
  have hs := prepared.heap e.entry.area access grant (e.scratch.keep memory.effect) write
  have record := (run.record e.entry.area e.frame).allocate e.entry.area access atCall.delta
  have clean := hs.handler record e.layout.handler
    (atCall.delta.readable _ _ (memory.effect.readable _ _ e.layout.area.readable))
  refine ⟨w,dest,j,checks,z,ys ++ mid,more ++ es,tail,native,pre,guard,resource,retained,time,valid,
    fun enabled => Lifetime.cancel_armed due enabled e.fresh,
    by rw [← List.append_assoc,List.length_append,List.length_append];omega,
    pc,args,beginning,scaled,cert.join steps,total,enter,arg,data,space,⟨size,bounds⟩,?_,total.append arrive,tailSafe,bindSafe⟩
  rw [mem]
  exact (clean.edited area handler (stage.loaded.support_after Service.enableSelect)).ready
    e.entry.area active.slide grant.tls

end Timer

end Discv5.ShellReceive.MacOS.ARM64
