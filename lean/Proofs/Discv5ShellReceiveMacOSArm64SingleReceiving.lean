import Proofs.Discv5ShellReceiveMacOSArm64SingleCut
import Proofs.Discv5ShellReceiveMacOSArm64ReceivingPhysical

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
    {poll : SocketPoll (samples.wait s)} {output : PollOutput}

def AtSingleReceive (watch : Address → Prop) (s : State) (exports : String → Address) (api : Address)
    (samples : ClockSamples) (l : Loader) (trace : Trace) (p : ProcessView)
    (req : ReceiveRequest) (wait : ABICompletion) (output : PollOutput) : Prop :=
  let c := context s exports p
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks z ys more tail native,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    ReadyFrame s z exports p ∧ (xs ++ ys ++ tail).length ≤ 96 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more (changeBytes (j.advance c pollImport).writes z)
      (checks ++ [singleCheck c ((s.mem.read64 (s.readReg64 .x0)).truncate 32)
        (samples.wait s) wait output]) ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) (changeBytes (j.advance c pollImport).writes z) ∧
    native.pc = exports (NativeService.common .receive).symbol ∧
    request (.common .receive) native = receiveArg c req ∧
    native.mem.read32 (c.sp+192) = BitVec.ofNat 32 req.addressCapacity ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys ++ tail)
      (((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) ++ (j.advance c pollImport).events c receiveImport)
      native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ (j.advance c pollImport).events c receiveImport, SafeBoundary watch s.pc e)

theorem Execution.single_receiving_physical
    (h : Execution s exports api samples trace actions t)
    (e : WaitLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (area : LoadArea watch (context s exports p)) (socket : SocketBytes watch s) (b : Buffers s p req)
    (single : samples.wait s = .immediate ∨ samples.wait s = .infinite)
    (tls : ∀ i < 272, Apart (savedBase s + BitVec.ofNat 64 i) p.errnoAddress 4)
    (wait : ABICompletion) (native : output.Matches poll)
    (ready : pollDest poll = 180) (receive : ABICompletion) :
    AtSingleReceive watch s exports api samples l trace p req wait output := by
  obtain ⟨w,dest,pre,len,pc,args,beginning,scaled,loaded⟩ := h.loaded_scale e layout last init area
  obtain ⟨u,j,checks,choice,header,active,space,target,access,fd,first⟩ :=
    single_decision e pre loaded area socket b
  obtain ⟨call,r,boundary,response,hv,saved,kept,safe,stage⟩ :=
    single_poll_stage active space target single tls first.loaded area access wait native
  obtain ⟨ys,more,bound,cert,path⟩ := (first.append stage).attach scaled
  let ctx := context s exports p
  let v := afterPoll s.pc call poll wait r
  have accessV : SocketArea watch ctx v := by
    intro a m
    rw [show v.readReg64 (.gpr 19) = s.readReg64 .x0 from kept.socket.trans header.context]
    exact socket a m
  have binder : (j.advance ctx pollImport).binder = l.binder := choice.binder
  rw [fd] at cert
  have frame := ready_frame wait header space boundary response ready
  have entry := datagram_grant e b frame b.context
  obtain ⟨tail,dst,n,enter,arg,size,_,run,tailSafe,bindSafe,_⟩ :=
    receive_arrival entry frame.stack frame.event stage.loaded area accessV receive
  rw [binder] at run
  exact ⟨w,dest,j,checks,v,ys,more,tail,dst,pre,choice,frame,
    by simp only [List.length_append];omega,pc,args,beginning,scaled,cert,path,enter,arg,size,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
