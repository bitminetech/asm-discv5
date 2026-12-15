import Proofs.Discv5ShellReceiveMacOSArm64BindingRun
import Proofs.Discv5ShellReceiveMacOSArm64AmbientStart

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

variable {s t : State} {base stop binder : Address} {exports : String → Address}
    {xs : List Observation}

theorem linked_ambient (h : LinkedRun base stop s xs t) : Ambient s t := by
  induction h with
  | done => exact .refl _
  | next step _ ih =>
    rcases step with localStep | ⟨i,member,importStep⟩
    · obtain ⟨ins,j,live,away,pc,dec,fetch,_,rfl⟩ := localStep
      have part := Segment.step j live away pc dec fetch (.done _)
      exact part.ambient.trans ih
    · obtain ⟨_,_,_,site,live,pc,dec,fetch,_,rfl⟩ := importStep
      have part := ImportedExec.step site live pc dec fetch (.done _)
      exact (part.ambient member).trans ih

theorem action_ambient {a : Action} (h : Perform base exports s a xs t) : Ambient s t := by
  cases h with
  | native => exact resume_ambient _ _ _
  | endpoint pc entry link done => exact endpoint_ambient entry pc link done

theorem event_ambient {ev : Binding.Event}
    (h : Series.combine (Perform base exports) (Binding.ResolveEvent base binder exports)
      s ev xs t) : Ambient s t := by
  cases ev with
  | inl => exact action_ambient h
  | inr =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem binding_ambient {schedule : List Binding.Event}
    (h : Binding.Run base stop binder exports s xs schedule t) : Ambient s t := by
  induction h with
  | finish run => exact linked_ambient run
  | boundary front action _ ih =>
    exact (linked_ambient front).trans ((event_ambient action).trans ih)

end Discv5.ShellReceive.MacOS.ARM64
