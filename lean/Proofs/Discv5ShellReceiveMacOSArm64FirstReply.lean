import Proofs.Discv5ShellReceiveMacOSArm64OverlayReply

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

theorem Execution.first_reply (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) :
    ∃ w, BeforeImport s exports api samples tr w ∧
      ∀ edits : ByteEdits, (∀ d ∈ edits, BeforeWait s d.1) →
      let start := changeBytes edits w
      let target := exports timebaseImport.symbol
      ThroughClock s api samples tr (guardTrace s) (changeBytes edits s) start ∧
      ∀ binder pending,
      Binding.Footprint (s.pc-Linked.base) timebaseImport pending (fun z => ¬ SaveByte s z) →
      Binding.SlotMemory (s.pc-Linked.base) (savedBase s) binder target timebaseImport
        (changeBytes edits s) pending →
      let dest := Binding.arrival s.pc binder target timebaseImport start pending
      let xs := Binding.route s.pc timebaseImport start pending
      Binding.Transfer s.pc (s.readReg64 .lr) binder target timebaseImport pending start xs dest ∧
        xs.length = (if pending then 11 else 3) ∧
        dest.pc = exports NativeService.timebase.symbol ∧ dest.sp = savedBase s ∧
        dest.readReg64 .lr = sitePC s.pc 13 ∧ request .timebase dest = .timebase (savedBase s+216) ∧
        dest.mem.read64 (timebaseImport.pointerSlot+(s.pc-Linked.base)) = target ∧
        let writes := edits ++ Binding.bindingWrites (s.pc-Linked.base) (savedBase s)
          target timebaseImport pending
        let out := savedBase s + 216
        let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
        (∀ d ∈ writes, Apart d.1 out 8) →
        Perform s.pc exports dest
          (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13) samples.scale (copy dest.mem))
          [] (changeBytes writes (resume w samples.scale (copy w.mem))) := by
  obtain ⟨w,pre,run⟩ := h.initial_dispatch e layout last
  refine ⟨w,pre,?_⟩
  intro edits safe
  obtain ⟨front,dispatch⟩ := run edits safe
  refine ⟨front,?_⟩
  intro binder pending footprint initial
  obtain ⟨transfer,n,pc,stack,link,arg,pointer,reply⟩ := dispatch binder pending footprint initial
  refine ⟨transfer,n,pc,stack,link,arg,pointer,?_⟩
  dsimp only
  intro free
  have mem := Binding.arrival_overlay s.pc binder (exports timebaseImport.symbol)
    timebaseImport w edits pending pre.2.1.aligned
  rw [pre.2.2.2.1] at mem
  rw [mem,Binding.timebase_reply _ _ _ _ _ free,← Binding.resume_overlay]
  exact reply _ _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
