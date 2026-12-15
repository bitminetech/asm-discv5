import Proofs.Discv5ShellReceiveMacOSArm64Physical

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

variable {s t u v : State} {api : Address} {exports : String → Address}
    {tr more : Trace} {samples : ClockSamples} {actions : List Action}
    {xs ys : List Observation}
variable {binder : Address} {edits : ByteEdits} {schedule used : List Binding.Event}


theorem loaded_child {process : ProcessView} (e : WaitLoans s api exports process)
    (edits : ByteEdits) : ExternalPC s.pc (changeBytes edits (Now.childState s)).pc :=
  ByteEdits.preserve (put := patch) (P := fun v : State => ExternalPC s.pc v.pc) (clock_external e)
    (fun _ prev _ _ => prev)

theorem Physical.bounded {process : ProcessView} (e : WaitLoans s api exports process)
    (loader : ExternalPC s.pc binder) (layout : ExportLayout s.pc exports)
    (h : Physical s exports api binder samples edits tr xs schedule t)
    (last : ExternalPC s.pc t.pc)
    (part : Physical s exports api binder samples edits more ys used u)
    (fits : ∃ suffix, schedule = used ++ suffix) :
    more.start.entry = tr.start.entry ∧ more.start.clock = tr.start.clock ∧ ys.length ≤ xs.length ∧
      ∃ suffix remaining, xs = ys ++ suffix ∧ schedule = used ++ remaining ∧
        Binding.Run s.pc (s.readReg64 .lr) binder exports u suffix remaining t := by
  obtain ⟨front,_,first,run⟩ := part
  obtain ⟨other,_,second,done⟩ := h
  have child := loaded_child e edits
  have lead := (LinkedRun.unique front other child child).1
  obtain ⟨rfl,eq⟩ := first.unique second
  obtain ⟨suffix,remaining,trace,inputs,rest⟩ := Series.bounded
    (Binding.rules loader layout) run done last.outside fits
  exact ⟨lead,eq,by rw [trace,List.length_append]; omega,suffix,remaining,trace,inputs,rest⟩

theorem Physical.unique {process : ProcessView} (e : WaitLoans s api exports process)
    (loader : ExternalPC s.pc binder) (layout : ExportLayout s.pc exports)
    (h : Physical s exports api binder samples edits tr xs schedule t)
    (alt : Physical s exports api binder samples edits more ys schedule u)
    (left : ExternalPC s.pc t.pc) (right : ExternalPC s.pc u.pc) :
    tr.start.entry = more.start.entry ∧ tr.start.clock = more.start.clock ∧ xs = ys ∧ t = u := by
  obtain ⟨front,_,first,run⟩ := h
  obtain ⟨other,_,second,done⟩ := alt
  have child := loaded_child e edits
  have lead := (LinkedRun.unique front other child child).1
  obtain ⟨rfl,eq⟩ := first.unique second
  exact ⟨lead,eq,Series.unique (Binding.rules loader layout) run done left.outside right.outside⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
