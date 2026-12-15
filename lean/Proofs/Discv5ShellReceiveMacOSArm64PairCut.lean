import Proofs.Discv5ShellReceiveMacOSArm64RegistrationCut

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

def AtPairPoll (watch : Address → Prop) (s : State) (exports : String → Address) (api : Address) (samples : ClockSamples)
    (l : Loader) (trace : Trace) (p : ProcessView) (req : ReceiveRequest)
    (table : DescriptorTable) (q : Queue) (old : CancelState) (r : QueueOutput) (due : Nat)
    (abi : TimerABI) (reg : Registration samples.origin due) (result : RegisterOutput reg) : Prop :=
  let c := context s exports p
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks v z ys more tail native,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    (v.readReg64 (.gpr 24)).toNat = due ∧
    z.mem = registerMemory c (timerRecord v.mem c.sp (v.readReg64 (.gpr 24))) reg ∧
    Armed old table q due ∧ Owns (reserve table q) req.socket ∧
    reg.timer.Due due ∧ reg.timer.ActivationValid samples.origin ∧
    (old = .enabled → Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
      ⟨.cancelled,table,.enabled,q.previousHandler⟩) ∧
    (xs ++ ys ++ tail).length ≤ 170 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more (changeBytes ((j.setup c).advance c Service.installTimer.image).writes z)
      (checks ++ (setupChecks c old abi.setup r ++ [registerCheck c v reg result abi.install])) ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) (changeBytes ((j.setup c).advance c Service.installTimer.image).writes z) ∧
    native.pc = exports (NativeService.common .poll).symbol ∧
    request (.common .poll) native = .common (.poll (c.sp+200) 2 0xffffffff) ∧
    PollArray c.sp (s.mem.read64 (s.readReg64 .x0)) (timerFD q) native.mem ∧
    native.mem.read32 (c.sp+200) = readFD req ∧
    CleanupReady c native.mem q 0 ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys ++ tail)
      (((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) ++
          ((j.setup c).advance c Service.installTimer.image).events c Service.pairPoll.image)
      native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ ((j.setup c).advance c Service.installTimer.image).events c Service.pairPoll.image, SafeBoundary watch s.pc e)

theorem Execution.pair_physical (h : Execution s exports api samples trace actions t)
    (e : TimerLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due)
    (head : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s p req) (apart : SocketApart s p)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (result : RegisterOutput reg) (receipt : reg.copyout = some (registrationReceipt 0))
    (wait : ABICompletion)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : ∀ a, (Binding.LoaderByte (s.pc-Linked.base) (savedBase s) a ∨ watch a) → Apart a (s.readReg64 .x0) 8) :
    AtPairPoll watch s exports api samples l trace p req table q old r due abi reg result := by
  obtain ⟨w,dest,pre,len,pc,args,beginning,scaled,loaded⟩ := h.loaded_scale e.wait layout last init area
  obtain ⟨start,u,front,_,entry⟩ := timer_start e mode
  obtain ⟨j,checks,choice,first⟩ := decision_stage front pre entry.active loaded area
  let ctx := context s exports p
  obtain ⟨thread,_⟩ := head.keep entry.atWait
  have writable := ((wait_changes p entry.atWait).writable _ _).trans e.wait.frame
  obtain ⟨lead,v,run,n,state,stage⟩ := setup_stage e.area entry.active entry.site entry.read
    writable thread old abi.setup r opened first.loaded area handler
  have setup : Setup s api exports p samples due old abi.setup r ⟨start,lead⟩ u v :=
    ⟨front,entry,run,state⟩
  obtain ⟨mid,z,arm,_,active,spills,kept,zero,route,write,mem,second⟩ :=
    registration_stage e.area ⟨state.active,state.pc,state.access⟩
      (setup.read (canRead_slice _ _ 208 4 _ (by decide) frame))
      (setup.read (canRead_slice _ _ 128 8 _ (by decide) frame)) reg result abi.install stage.loaded area
  have installed : RegistrationRun s api exports p samples due old abi.setup r reg result abi.install
      ⟨start,lead ++ mid⟩ u v z := ⟨⟨lead,mid,rfl,setup,arm⟩⟩
  have grant := installed.release e head opened frame mem
  have effect := installed.effect (abi := abi) (state.args.trans kept) mem
  have fd := effect.socket_word b apart
  have separate : SocketArea watch ctx z := by
    intro addr m
    rw [effect.socket];exact socket addr m
  obtain ⟨ys,more,bound,cert,path⟩ := (first.append (stage.append second)).attach scaled
  obtain ⟨tail,native,m,enter,arg,data,eq,steps,tailSafe,bindSafe⟩ :=
    pair_arrival e.area ⟨active,(installed_timer route receipt).1,write⟩ (effect.socket_read e)
      second.loaded area separate wait
  rw [grant.fd,fd] at data
  have changed := poll_work ctx (pollSocket z) z.mem
  have record : HandlerRecord ctx (pollMemory ctx.sp (pollSocket z) z.mem) := by
    apply (setup.record frame).work e.area
    refine Changes.trans ?_ changed
    rw [mem]
    exact (record_work ctx _ _).trans (register_work ctx _ reg)
  have clean := (grant.preserve e.area changed).handler record head.handler
    (changed.readable _ _ (effect.effect.readable _ _ head.area.readable))
  have binder : ((j.setup ctx).advance ctx Service.installTimer.image).binder = l.binder := choice.binder
  rw [binder] at steps
  obtain ⟨time,valid⟩ := Registration.active_or_enqueued receipt
  refine ⟨w,dest,j,checks,v,z,ys,more,tail,native,pre,choice,by rw [state.tick];exact entry.tick,
    mem,⟨owns_queue old fresh,.arm ..⟩,reserve_preserves_socket table q req.socket fresh owner,time,valid,
    fun enabled => Lifetime.cancel_armed due enabled fresh,by simp only [List.length_append];omega,
    pc,args,beginning,scaled,cert,path,enter,arg,data,data.first.trans (congrArg UInt32.toBitVec b.fd),
    ?_,path.append steps,tailSafe,bindSafe⟩
  rw [eq]
  exact (clean.edited area handler (second.loaded.support_after Service.pairPoll)).ready
    e.area active.slide grant.tls

end Timer

end Discv5.ShellReceive.MacOS.ARM64
