import Proofs.Discv5ShellReceiveMacOSArm64LinkedAmbient
import Proofs.Discv5ShellReceiveMacOSArm64Physical
import Proofs.Discv5ShellReceiveMacOSArm64EditedClock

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

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


variable {exports : String → Address} {api binder : Address} {samples : ClockSamples}
    {xs : List Observation} {p : ProcessView} {edits : ByteEdits}
    {schedule : List Binding.Event} {trace : Trace}

theorem loaded_clock_ambient (e : WaitLoans s api exports p)
    (safe : ∀ w ∈ edits, Clock.Elsewhere (Now.childState s) w.1)
    (run : Clock.Complete s api samples.first (changeBytes edits (Now.childState s))
      trace.start.clock t) : Ambient (changeBytes edits (Now.childState s)) t := by
  cases edits with
  | nil => exact (clock_ambient e run).1
  | cons w ws =>
    have grant := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
    obtain ⟨entry,pc,link,_⟩ := Clock.edited_entry grant safe (safe w (List.mem_cons_self ..))
    unfold Clock.Complete at run
    rw [← pc.trans (Clock.links e).1,← link.trans (Clock.links e).2] at run
    let checked := _root_.ARM64.MacOS.discv5_shell_now.equal
    have regs := checked.abi _ _ _ _ _ entry run
    have effect := checked.effects _ _ _ _ _ entry run
    have tls := congrArg State.tpidrEl0 effect.1
    exact ⟨tls,regs.2.2.2.2,fun r kept => by
      simp only [State.readReg64,regs.2.2.2.1 r (unspilled_range kept).1]⟩

theorem Physical.ambient (e : WaitLoans s api exports p)
    (safe : ∀ w ∈ edits, Clock.Elsewhere (Now.childState s) w.1)
    (h : Physical s exports api binder samples edits trace xs schedule t) : Ambient s t := by
  obtain ⟨start,_,now,body⟩ := h
  have initial : Ambient s (changeBytes edits s) :=
    ByteEdits.preserve (put := patch) (P := Ambient s) (.refl _)
      (fun _ prev _ _ => prev.trans ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩)
  have clock := loaded_clock_ambient (trace := trace) (samples := samples) e safe now
  exact initial.trans ((linked_ambient start).trans (clock.trans (binding_ambient body)))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
