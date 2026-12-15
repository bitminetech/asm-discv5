import Proofs.Discv5ShellReceiveMacOSArm64LocalPrefix
import Proofs.Discv5ShellReceiveMacOSArm64PeerChanges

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


namespace Timer

variable {s v : State} {api a : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}


def ThroughClock (s : State) (api : Address) (samples : ClockSamples)
    (tr : Trace) (xs : List Observation) (initial t : State) :=
  ∃ child post, LinkedRun s.pc (s.readReg64 .lr) initial tr.start.entry child ∧
    Clock.Complete s api samples.first child tr.start.clock post ∧
    LinkedRun s.pc (s.readReg64 .lr) post xs t

theorem Execution.edited (e : WaitLoans s api exports process)
    (h : Execution s exports api samples tr actions v) {xs : List Observation} {u : State}
    (start : Starts s api samples tr xs u) (edits : ByteEdits)
    (pre : ∀ w ∈ edits, BeforeWait s w.1)
    (safe : ∀ w ∈ edits, ∀ o ∈ xs, Independent w.1 o) :
    ThroughClock s api samples tr xs (changeBytes edits s) (changeBytes edits u) := by
  obtain ⟨x,now,run⟩ := start
  have entry : ∀ w ∈ edits, ∀ o ∈ tr.start.entry, Independent w.1 o := by
    intro w m
    have d := pre w m
    exact h.entry_apart e d.code d.frame
  have front := h.choose_spec.1
  refine ⟨changeBytes edits (Now.childState s),changeBytes edits x,
    LinkedRun.changes front.block entry,?_,LinkedRun.changes run safe⟩
  have grant := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
  obtain ⟨pc,link⟩ := Clock.links e
  unfold Clock.Complete
  rw [← pc,← link] at now ⊢
  exact Clock.change_many grant now (fun w m => (pre w m).clock)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
