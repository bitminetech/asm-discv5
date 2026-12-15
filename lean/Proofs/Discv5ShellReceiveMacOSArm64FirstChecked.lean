import Proofs.Discv5ShellReceiveMacOSArm64DispatchSeparate

namespace Discv5.ShellReceive.MacOS.ARM64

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

variable {s t : State} {api : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}

theorem Execution.first_checked (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) {binder : Address} {edits : ByteEdits} {pending : Bool}
    (loader : ExternalPC s.pc binder)
    (load : Loading s exports binder edits pending) :
    let writes := firstWrites s exports edits pending
    let used := Binding.events timebaseImport (savedBase s-16) pending
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w xs dest, BeforeImport s exports api samples tr w ∧
      xs = firstPath s pending ∧ xs.length = (if pending then 15 else 7) ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api binder samples edits tr xs used dest ∧
      (∀ more ys u, Physical s exports api binder samples edits more ys used u →
        ExternalPC s.pc u.pc → tr.start.entry = more.start.entry ∧ tr.start.clock = more.start.clock ∧
          xs = ys ∧ dest = u) ∧
      (∀ a, DispatchApart s a → ∀ b,
        Physical s exports api binder samples (edits ++ [(a,b)]) tr xs used (patch dest a b) ∧
        ∀ n, n ≤ tr.start.entry.length + tr.start.clock.length + xs.length →
          ∃ mid, PhysicalCut binder xs s exports api samples tr (changeBytes edits s) n mid ∧
            PhysicalCut binder xs s exports api samples tr (patch (changeBytes edits s) a b) n (patch mid a b)) ∧
      Physical s exports api binder samples edits tr xs
        (used ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))])
        (changeBytes writes (resume w samples.scale (copy w.mem))) := by
  obtain ⟨w,xs,dest,pre,rfl,n,pc,arg,run,response⟩ := h.begin_physical e layout last load
  refine ⟨w,_,dest,pre,rfl,n,pc,arg,run,?_,?_,response⟩
  · intro more ys u other ext
    exact run.unique e loader layout other (by rw [pc]; exact layout .timebase) ext
  intro a away b
  have safe := h.first_separate e away pending
  have clock := fun d m => (load.safe d m).clock
  refine ⟨?_,run.prefix_peer e clock safe b⟩
  have peer := run.peer e clock safe b
  cases pending <;> exact peer

end Timer

end Discv5.ShellReceive.MacOS.ARM64
