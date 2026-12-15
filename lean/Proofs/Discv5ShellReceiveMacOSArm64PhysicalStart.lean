import Proofs.Discv5ShellReceiveMacOSArm64PhysicalBound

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

def firstPath (s : State) (pending : Bool) :=
  guardTrace s ++ if pending then Binding.firstTrace (s.pc-Linked.base) (savedBase s) timebaseImport
    else trampolineTrace (s.pc-Linked.base) timebaseImport

def firstWrites (s : State) (exports : String → Address) (edits : ByteEdits) (pending : Bool) :=
  edits ++ Binding.bindingWrites (s.pc-Linked.base) (savedBase s)
    (exports timebaseImport.symbol) timebaseImport pending

structure Loading (s : State) (exports : String → Address) (binder : Address)
    (edits : ByteEdits) (pending : Bool) : Prop where
  safe : ∀ d ∈ edits, BeforeWait s d.1
  keep : Binding.Footprint (s.pc-Linked.base) timebaseImport pending (fun z => ¬ SaveByte s z)
  memory : Binding.SlotMemory (s.pc-Linked.base) (savedBase s) binder (exports timebaseImport.symbol)
    timebaseImport (changeBytes edits s) pending
  free : ∀ d ∈ firstWrites s exports edits pending, Apart d.1 (savedBase s+216) 8

theorem Execution.begin_physical (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) {binder : Address} {edits : ByteEdits} {pending : Bool}
    (load : Loading s exports binder edits pending) :
    let writes := firstWrites s exports edits pending
    let used := Binding.events timebaseImport (savedBase s-16) pending
    let out := savedBase s + 216
    let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
    ∃ w xs dest, BeforeImport s exports api samples tr w ∧
      xs = firstPath s pending ∧ xs.length = (if pending then 15 else 7) ∧
      dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
      Physical s exports api binder samples edits tr xs used dest ∧
      Physical s exports api binder samples edits tr xs
        (used ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
          samples.scale (copy dest.mem))])
        (changeBytes writes (resume w samples.scale (copy w.mem))) := by
  obtain ⟨w,pre,beginRun⟩ := h.first_reply e layout last
  obtain ⟨front,dispatch⟩ := beginRun edits load.safe
  obtain ⟨transfer,n,pc,stack,_,arg,_,response⟩ := dispatch binder pending load.keep load.memory
  have member := pre.2.1.image
  have run := front.physical h load.safe e
    (Binding.Transfer.run (exports := exports) transfer member
      (fun lazy => (load.memory.mapping lazy).lazySlot))
  rw [stack] at run
  have pos : (changeBytes edits w).sp = savedBase s :=
    (Binding.edited_arguments w edits).stack.trans pre.2.2.2.1
  refine ⟨w,_,_,pre,?_,?_,pc,arg,run,run.reply (response load.free)⟩
  · simp only [firstPath,Binding.route,pos]
  rw [List.length_append,n]
  cases pending <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
