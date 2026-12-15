import Proofs.Discv5ShellReceiveMacOSArm64InitialLoader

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

variable {trace : Trace} {schedule : List Binding.Event} {k : Loader} {edits : ByteEdits}
    {checks : List Contract} {bound : Nat} {api : Address} {exports : String → Address}
    {samples : ClockSamples} {p : ProcessView} {u v : State}

theorem Stage.attach (path : Stage watch (context s exports p) u v l k bound checks)
    (front : Physical s exports api l.binder samples edits trace tr schedule (changeBytes l.writes u)) :
    ∃ ys events, ys.length ≤ bound ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc l.binder exports) (changeBytes l.writes u) ys events
          (changeBytes k.writes v) checks ∧
      Physical s exports api l.binder samples edits trace (tr ++ ys) (schedule ++ events)
        (changeBytes k.writes v) := by
  obtain ⟨ys,events,len,h⟩ := path.path
  exact ⟨ys,events,len,h,front.append h.run⟩

theorem Execution.loaded_scale {actions : List Action}
    (h : Execution s exports api samples trace actions t)
    (e : WaitLoans s api exports p) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) (init : InitialLoader s exports p l)
    (area : LoadArea watch (context s exports p)) :
    let c := context s exports p
    let k := l.advance c timebaseImport
    let xs := firstPath s (l.flags timebaseImport.pointerSlot)
    let events := l.events c timebaseImport
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w dest, BeforeImport s exports api samples trace w ∧
      xs.length ≤ 15 ∧ dest.pc = exports NativeService.timebase.symbol ∧
      request .timebase dest = .timebase out ∧
      Physical s exports api l.binder samples l.writes trace xs events dest ∧
      Physical s exports api l.binder samples l.writes trace xs
        (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
      LoadedAt c (afterScale s w samples) k := by
  obtain ⟨w,_,dest,before,rfl,len,pc,args,run,done⟩ :=
    h.begin_physical e layout last (init.first area)
  refine ⟨w,dest,before,?_,pc,args,run,done,init.scale area before⟩
  rw [len];split <;> decide

end Timer

end Discv5.ShellReceive.MacOS.ARM64
