import Proofs.Discv5ShellReceiveMacOSArm64SocketPhysical
import Proofs.Discv5ShellReceiveMacOSArm64FailedReceiveResult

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

open Discv5.ShellReceive (Event)

def AtPairReceive (watch : Address → Prop) (s : State) (exports : String → Address) (api : Address)
    (samples : ClockSamples) (l : Loader) (trace : Trace) (p : ProcessView)
    (req : ReceiveRequest) (table : DescriptorTable) (q : Queue) (old : CancelState)
    (r : QueueOutput) (due : Nat) (abi : TimerABI) (reg : Registration samples.origin due)
    (result : RegisterOutput reg) (wait : ABICompletion) (x : BitVec 16) (y : BitVec 16)
    (ready : x ≠ 0)
    (output : PairOutput (PairPollResult.socket (due := due)
      (origin := samples.origin) x y ready)) : Prop :=
  let c := context s exports p
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks z ys more tail native,
    BeforeImport s exports api samples trace w ∧
    GuardChoice c samples k j checks ∧
    Armed old table q due ∧ Owns (reserve table q) req.socket ∧
    reg.timer.Due due ∧ reg.timer.ActivationValid samples.origin ∧
    Disarmed old table q due ∧ Owns table req.socket ∧
    SavedFrame (Now.childState s) z ∧ ReadyFrame s z exports p ∧
    LoadedAt c z ((j.polled c).released c) ∧
    (xs ++ ys).length ≤ 226 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more (changeBytes ((j.polled c).released c).writes z)
      ((checks ++ pollChecks c old abi r reg result wait output) ++
        releaseChecks c old q abi.release) ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) (changeBytes ((j.polled c).released c).writes z) ∧
    (xs ++ ys ++ tail).length ≤ 246 ∧ native.pc = exports (NativeService.common .receive).symbol ∧
    request (.common .receive) native = receiveArg c req ∧
    native.mem.read32 (c.sp+192) = BitVec.ofNat 32 req.addressCapacity ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys ++ tail)
      (((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) ++ ((j.polled c).released c).events c receiveImport)
      native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ ((j.polled c).released c).events c receiveImport, SafeBoundary watch s.pc e)

theorem Execution.receiving_physical {x y : BitVec 16} {ready : x ≠ 0}
    (h : Execution s exports api samples trace actions t)
    (e : TimerLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due)
    (head : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s p req) (apart : SocketApart s p)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (result : RegisterOutput reg) (receipt : reg.copyout = some (registrationReceipt 0))
    (wait : ABICompletion) (output : PairOutput (PairPollResult.socket (due := due)
      (origin := samples.origin) x y ready))
    (receive : ABICompletion)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : ∀ a, (Binding.LoaderByte (s.pc-Linked.base) (savedBase s) a ∨ watch a) → Apart a (s.readReg64 .x0) 8) :
    AtPairReceive watch s exports api samples l trace p req table q old r due abi reg result wait x y ready output := by
  obtain ⟨w,dest,j,checks,v,ys,more,pre,choice,armed,kept,time,valid,free,owned,saved,frameV,
    loaded,len,pc,args,beginning,scaled,cert,path⟩ :=
    h.socket_physical e layout last init mode head frame b apart fresh owner old abi opened
      result receipt wait output area handler socket
  let ctx := context s exports p
  have entry := datagram_grant e.wait b frameV b.context
  have access : SocketArea watch ctx v := by
    intro a m
    rw [frameV.context]
    exact socket a m
  have binder : ((j.polled ctx).released ctx).binder = l.binder := choice.binder
  obtain ⟨tail,native,n,enter,reqArg,size,_,run,tailSafe,bindSafe,_⟩ :=
    receive_arrival entry frameV.stack frameV.event loaded area access receive
  rw [binder] at run
  exact ⟨w,dest,j,checks,v,ys,more,tail,native,pre,choice,armed,kept,time,valid,free,owned,saved,
    frameV,loaded,len,pc,args,beginning,scaled,cert,path,by rw [List.length_append];omega,
    enter,reqArg,size,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
