import Proofs.Discv5ShellReceiveMacOSArm64DispatchEdited
import Proofs.Discv5ShellReceiveMacOSArm64OpeningRuns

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

def BeforeImport (s : State) (exports : String → Address) (api : Address) (samples : ClockSamples)
    (tr : Trace) (w : State) :=
  Starts s api samples tr (guardTrace s) w ∧
    Binding.Ready (s.pc-Linked.base) (exports timebaseImport.symbol) timebaseImport w ∧
    request .timebase w = .timebase (savedBase s+216) ∧ w.sp = savedBase s ∧
    w.readReg64 .lr = sitePC s.pc 13 ∧ w.mem = Now.afterSaves s

theorem Execution.before_import (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) : ∃ w, BeforeImport s exports api samples tr w := by
  obtain ⟨v,_,_,loans,pc,live,stack,memory,_,start,_⟩ := h.guard e layout last
  have member : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  have call : (timebaseArgs v).pc = s.pc + BitVec.ofNat 64 timebaseImport.callOffset := by
    change v.pc + 4 + 4 + 4 = s.pc + 48#64
    rw [pc]
    simp [sitePC,BitVec.add_assoc]
  have ready := invocation_ready (s := timebaseArgs v) member loans.frame.imports loans.slide call live
  refine ⟨_,start,ready,?_,stack,?_,memory⟩
  · change Request.timebase (v.sp+216) = _
    rw [stack]
  · change (timebaseArgs v).pc + 4 = _
    rw [call]
    change s.pc + 48#64 + 4 = s.pc + 52#64
    rw [BitVec.add_assoc]
    rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
