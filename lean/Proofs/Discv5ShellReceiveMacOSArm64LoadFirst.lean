import Proofs.Discv5ShellReceiveMacOSArm64BeforeImport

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

/-- Replay up to the clock conversion API with the actual loader slot
contents. The returned memory in a native reply is always explicit. -/
theorem Execution.load_first (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) :
    ∃ w, BeforeImport s exports api samples tr w ∧
      ∀ edits : ByteEdits, (∀ d ∈ edits, BeforeWait s d.1) →
      let start := changeBytes edits w
      let target := exports timebaseImport.symbol
      ThroughClock s api samples tr (guardTrace s) (changeBytes edits s) start ∧
      ∀ binder pending, Binding.SlotState s.pc binder target timebaseImport start pending →
      let dest := Binding.arrival s.pc binder target timebaseImport start pending
      let xs := Binding.route s.pc timebaseImport start pending
      Binding.Transfer s.pc (s.readReg64 .lr) binder target timebaseImport pending start xs dest ∧
        xs.length = (if pending then 11 else 3) ∧
        dest.pc = exports NativeService.timebase.symbol ∧ dest.sp = savedBase s ∧
        dest.readReg64 .lr = sitePC s.pc 13 ∧ request .timebase dest = .timebase (savedBase s+216) ∧
        dest.mem.read64 (timebaseImport.pointerSlot+(s.pc-Linked.base)) = target ∧
        ∀ abi r, Perform s.pc exports dest
          (.native .timebase (.timebase (savedBase s+216)) (savedBase s) (sitePC s.pc 13) abi r)
          [] (resume w abi r) := by
  obtain ⟨w,pre⟩ := h.before_import e layout last
  refine ⟨w,pre,?_⟩
  obtain ⟨start,_,arg,stack,link,_⟩ := pre
  intro edits safe
  refine ⟨Execution.edited e h start edits safe (fun d m => (safe d m).guard),?_⟩
  intro binder pending slot
  have site : serviceAt timebaseImport.callOffset = some .timebase := by decide +kernel
  obtain ⟨run,pc,same,value,call⟩ :=
    Binding.dispatch_edited (exports := exports) slot site (s.readReg64 .lr)
  refine ⟨run,Binding.route_length _ _ _ _,pc,same.stack.trans stack,same.link.trans link,
    (same.args _).trans arg,value,?_⟩
  intro abi r
  have reply := call abi r
  rw [arg,stack,Discv5.ShellEndpoint.ARM64.continuation,link] at reply
  exact reply

end Timer

end Discv5.ShellReceive.MacOS.ARM64
