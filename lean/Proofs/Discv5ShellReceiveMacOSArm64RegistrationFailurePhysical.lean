import Proofs.Discv5ShellReceiveMacOSArm64RegistrationFailureStage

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

theorem Execution.registration_failure_physical {errno : UInt32} (h : Execution s exports api samples trace actions t)
    (e : TimerLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due)
    (head : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (result : RegisterOutput reg) (failed : Failure reg errno)
    (idle : IdleArea watch (context s exports p))
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p)) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w dest j checks z ys more,
      BeforeImport s exports api samples trace w ∧
      GuardChoice c samples k j checks ∧
      OwnsQueue old table q ∧ Owns (reserve table q) req.socket ∧
      Abort old table q ∧ Detached old table q ∧ Owns table req.socket ∧
      Completion req (samples.wait s) samples.origin (nativeIdle errno) ∧ nativeIdle errno ≠ .idle 0 ∧
      Now.ReturnedFrame s z ∧ EventImage z.mem (s.readReg64 .x2) (nativeIdle errno) ∧
      (xs ++ ys).length ≤ 227 ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
        ys more z
        (checks ++ registrationFailureChecks c old q abi r reg result) ∧
      Physical s exports api l.binder samples l.writes trace (xs ++ ys)
        ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) ++ more) z := by
  obtain ⟨w,dest,pre,len,pc,args,beginning,scaled,loaded⟩ := h.loaded_scale e.wait layout last init area
  obtain ⟨start,u,front,_,entry⟩ := timer_start e mode
  obtain ⟨j,checks,choice,first⟩ := decision_stage front pre entry.active loaded area
  obtain ⟨z,restored,img,stage⟩ := registration_failure_stage e entry front head frame old abi opened
    reg result failed first.loaded area handler idle
  obtain ⟨ys,more,n,cert,path⟩ := (first.append stage).attach scaled
  have actual := idle_code_edits (c := context s exports p) (code := UInt64.ofNat errno.toNat)
    img stage.loaded idle
  exact ⟨w,dest,j,checks,_,ys,more,pre,choice,owns_queue old fresh,
    reserve_preserves_socket table q req.socket fresh owner,Ownership.abortRegistration _ _ errno failed.valid,
    detached old fresh,owner,.registrationError due mode errno failed.valid,native_idle_nonzero _ failed.valid,
    returned_edits restored _,actual,by rw [List.length_append];omega,pc,args,beginning,scaled,cert,path⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
