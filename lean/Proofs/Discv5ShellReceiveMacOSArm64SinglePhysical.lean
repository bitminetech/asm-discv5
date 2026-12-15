import Proofs.Discv5ShellReceiveMacOSArm64SingleDecision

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

theorem Execution.single_physical
    (h : Execution s exports api samples trace actions t)
    (e : WaitLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (area : LoadArea watch (context s exports p)) (socket : SocketBytes watch s) (b : Buffers s p req)
    (single : samples.wait s = .immediate ∨ samples.wait s = .infinite)
    (tls : ∀ i < 272, Apart (savedBase s + BitVec.ofNat 64 i) p.errnoAddress 4)
    (wait : ABICompletion) (native : output.Matches poll)
    (receive lookup : ABICompletion) (reply : NativeReceive req)
    (ep : EndpointLayout s p) (child : ChildArea watch (context s exports p))
    (payload : ReceiveArea watch (context s exports p))
    (tailSpace : TailClear watch (s.readReg64 .x2) reply.value.toNat) (idle : IdleArea watch (context s exports p))
    (copy : pollDest poll = 180 → NativeCopy reply) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w dest j checks z event ys more,
      BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
      poll.finish req reply.reply = .returned event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) ∧
      Now.ReturnedFrame s z ∧ EventImage z.mem (s.readReg64 .x2) event ∧
      (xs ++ ys).length ≤ 174 ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
        ys more z
        ((checks ++ [singleCheck c ((s.mem.read64 (s.readReg64 .x0)).truncate 32)
          (samples.wait s) wait output]) ++ singleTailChecks c poll receive lookup reply) ∧
      Physical s exports api l.binder samples l.writes trace (xs ++ ys)
        ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) ++ more) z := by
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
  obtain ⟨tail,events,z,event,n,steps,back,img,finish⟩ :=
    single_tail hv rfl safe response rfl stage.loaded area accessV payload child idle receive
      lookup reply tailSpace (fun ok => ready_grants e b ep (ready_frame wait header space boundary response ok)
        receive reply (sender_copy _ _ (copy ok)))
  rw [binder] at steps
  have total := path.append steps.run
  rw [List.append_assoc,List.append_assoc] at total
  have done : Completion req (samples.wait s) samples.origin event :=
    SocketPoll.refines req reply.reply reply.accepted poll finish
  refine ⟨w,dest,j,checks,z,event,ys ++ tail,more ++ events,pre,choice,finish,done,?_,
    Now.restored_entry (saved_trans header.saved saved) back,img,
    by simp only [List.length_append];omega,pc,args,beginning,scaled,cert.join steps,total⟩
  intro zero
  subst event
  exact zero_idle_has_clock_evidence samples.ordered done

end Timer

end Discv5.ShellReceive.MacOS.ARM64
