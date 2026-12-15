import Proofs.Discv5ShellReceiveMacOSArm64BindingRun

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

/-- Replay from the loaded image. The two entry traces precede the body,
whose actions include each actual dyld resolution in execution order. -/
def Physical (s : State) (exports : String → Address) (api binder : Address) (samples : ClockSamples)
    (edits : ByteEdits) (tr : Trace) (xs : List Observation) (schedule : List Binding.Event) (t : State) :=
  let child := changeBytes edits (Now.childState s)
  LinkedRun s.pc (s.readReg64 .lr) (changeBytes edits s) tr.start.entry child ∧
  ∃ post, Clock.Complete s api samples.first child tr.start.clock post ∧
    Binding.Run s.pc (s.readReg64 .lr) binder exports post xs schedule t

theorem ThroughClock.physical (h : ThroughClock s api samples tr xs (changeBytes edits s) t)
    (exec : Execution s exports api samples tr actions v)
    (safe : ∀ w ∈ edits, BeforeWait s w.1)
    {process : ProcessView} (e : WaitLoans s api exports process)
    (tail : Binding.Run s.pc (s.readReg64 .lr) binder exports t ys schedule u) :
    Physical s exports api binder samples edits tr (xs ++ ys) schedule u := by
  obtain ⟨child,post,front,now,body⟩ := h
  have first := exec.choose_spec.1
  have entry : ∀ w ∈ edits, ∀ o ∈ tr.start.entry, Independent w.1 o := by
    intro w m
    have d := safe w m
    exact exec.entry_apart e d.code d.frame
  obtain ⟨_,rfl⟩ := Retired.same_length (step := LinkedStep s.pc (s.readReg64 .lr)) linked_unique front (LinkedRun.changes first.block entry) rfl
  exact ⟨front,_,now,Series.prepend body tail⟩

theorem Physical.append (h : Physical s exports api binder samples edits tr xs schedule t)
    (tail : Binding.Run s.pc (s.readReg64 .lr) binder exports t ys used u) :
    Physical s exports api binder samples edits tr (xs ++ ys) (schedule ++ used) u := by
  obtain ⟨front,_,now,body⟩ := h
  exact ⟨front,_,now,body.append tail⟩

theorem Physical.reply (h : Physical s exports api binder samples edits tr xs schedule t)
    {a : Action} (call : Perform s.pc exports t a [] u) :
    Physical s exports api binder samples edits tr xs (schedule ++ [.inl a]) u := by
  obtain ⟨front,_,now,body⟩ := h
  exact ⟨front,_,now,Binding.Run.reply body call⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
