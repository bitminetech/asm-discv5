import Proofs.Discv5ShellReceiveMacOSArm64SelectedIdleStage
import Proofs.Discv5ShellReceiveMacOSArm64SelectPhysical
import Proofs.Discv5ShellReceiveMacOSArm64IdlePhysical
import Proofs.Discv5ShellReceiveMacOSArm64HeapSocketStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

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


open Discv5.ShellReceive (Event)


theorem ThroughSelect.nested_write {bitmap : Address} {f : Fallback samples due q}
    {result : SelectCompletion due samples.origin} {outcome : SelectOutput result}
    (h : ThroughSelect s api exports p req bitmap f result outcome trace t)
    (write : NestedWrite (context s exports p) s.mem) :
    NestedWrite (context s exports p) t.mem := by
  obtain ⟨_,_,_,_,_,_,before,after⟩ := h
  exact (write.keep before.effect).keep after.delta

theorem selected_idle_edits {origin : Nat} {result : SelectCompletion due origin} {event : Event}
    (finish : SelectIdle result event) (img : EventImage t.mem c.event event)
    (loaded : LoadedAt c t l) (output : IdleArea watch c) :
    EventImage (changeBytes l.writes t).mem c.event event := by
  cases finish <;> exact idle_code_edits img loaded output

theorem Execution.selected_idle_physical {event : Event} {bitmap : Address}
    (h : Execution s exports api samples trace actions t)
    (e : SelectLoans s api exports p req table q bitmap)
    (layout : ExportLayout s.pc exports) (last : ExternalPC s.pc t.pc)
    (init : InitialLoader s exports p l)
    (mode : samples.wait s = .timer due) (f : Fallback samples due q)
    (area : LoadArea watch (context s exports p)) (handler : HandlerArea watch (context s exports p))
    (socket : SocketBytes watch s) (heap : BitmapArea watch (context s exports p) bitmap (readFD req) (timerFD q))
    {result : SelectCompletion due samples.origin} (outcome : SelectOutput result)
    (finish : SelectIdle result event) (idle : IdleArea watch (context s exports p))
    (room : NestedArea (context s exports p)) (write : NestedWrite (context s exports p) s.mem) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w dest j checks z ys more,
      BeforeImport s exports api samples trace w ∧
      GuardChoice c samples k j checks ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid samples.origin ∧
      Disarmed f.old table q due ∧ Owns table req.socket ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) ∧
      Now.ReturnedFrame s z ∧ EventImage z.mem (s.readReg64 .x2) event ∧
      (xs ++ ys).length ≤ 355 ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
        ys more z
        (((checks ++ pollChecks c f.old f.abi f.opened f.reg f.result f.wait f.output) ++
          selectChecks c f.old f.choice bitmap (readFD req) (timerFD q) outcome) ++
          selectedIdleChecks c f.old q result bitmap f.free f.abi.lookup f.abi.release) ∧
      Physical s exports api l.binder samples l.writes trace (xs ++ ys)
        ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) ++ more) z := by
  obtain ⟨w,dest,j,checks,v,ys,more,pre,choice,armed,kept,time,valid,⟨_,run⟩,saved,act,space,
    route,err,loaded,len,pc,args,beginning,scaled,cert,path⟩ :=
    h.select_physical e layout last init mode f area handler socket heap outcome
  obtain ⟨_,z,_,_,back,img,stage⟩ :=
    idle_selected_stage e.entry.area act space e.entry.wait.event err finish route f.abi.lookup f.free
      f.abi.release loaded area handler idle room (run.nested_write write)
  have actual := selected_idle_edits finish img stage.loaded idle
  obtain ⟨tail,events,n,steps⟩ := stage.path
  have binder : ((j.polled (context s exports p)).selected (context s exports p)).binder = l.binder := choice.binder
  rw [binder] at steps
  have total := path.append steps.run
  rw [List.append_assoc,List.append_assoc] at total
  have completed := finish.completion mode req
  refine ⟨w,dest,j,checks,_,ys ++ tail,more ++ events,pre,choice,armed,kept,time,valid,
    ⟨.exitPoll ..,detached f.old e.fresh⟩,e.owner,completed,?_,returned_edits (Now.restored_entry saved back) _,actual,?_,pc,args,beginning,scaled,
    cert.join steps,total⟩
  · intro zero
    subst event
    exact zero_idle_has_clock_evidence samples.ordered completed
  · rw [← List.append_assoc,List.length_append];omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
