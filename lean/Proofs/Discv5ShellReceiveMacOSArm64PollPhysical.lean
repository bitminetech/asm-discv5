import Proofs.Discv5ShellReceiveMacOSArm64DecisionStage
import Proofs.Discv5ShellReceiveMacOSArm64PollStage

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

theorem Execution.poll_physical (h : Execution s exports api samples trace actions t)
    (e : TimerLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due)
    (head : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s p req) (apart : SocketApart s p)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (result : RegisterOutput reg) (receipt : reg.copyout = some (registrationReceipt 0))
    (wait : ABICompletion) (output : PairOutput poll)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : ∀ a, (Binding.LoaderByte (s.pc-Linked.base) (savedBase s) a ∨ watch a) → Apart a (s.readReg64 .x0) 8) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w dest j checks z ys more,
      BeforeImport s exports api samples trace w ∧
      GuardChoice c samples k j checks ∧
      (∃ tr, ThroughPoll s api exports p samples due old abi r reg result wait poll output tr z) ∧
      SavedFrame (Now.childState s) z ∧ Active c z ∧
      ReleaseSpace c z.mem old q ∧ TimerMemory s z p ∧ PairRoute c z poll ∧ z.readReg64 (.gpr 23) = 0 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid samples.origin ∧
      LoadedAt c z (j.polled c) ∧
      (xs ++ ys).length ≤ 176 ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
        ys more (changeBytes (j.polled c).writes z)
        (checks ++ pollChecks c old abi r reg result wait output) ∧
      Physical s exports api l.binder samples l.writes trace (xs ++ ys)
        ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) ++ more) (changeBytes (j.polled c).writes z) := by
  obtain ⟨w,dest,pre,len,pc,args,beginning,scaled,loaded⟩ := h.loaded_scale e.wait layout last init area
  obtain ⟨start,u,front,_,entry⟩ := timer_start e mode
  obtain ⟨j,checks,choice,first⟩ := decision_stage front pre entry.active loaded area
  obtain ⟨_,z,pollRun,_,saved,active,space,memory,route,err,armed,kept,time,valid,path⟩ :=
    poll_stage e entry front head frame b apart fresh owner old abi opened reg result receipt wait
      output first.loaded area handler socket
  obtain ⟨ys,more,bound,certified,run⟩ := (first.append path).attach scaled
  exact ⟨w,dest,j,checks,z,ys,more,pre,choice,⟨_,pollRun⟩,saved,active,space,memory,route,err,
    armed,kept,time,valid,path.loaded,by rw [List.length_append];omega,pc,args,beginning,scaled,certified,run⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
