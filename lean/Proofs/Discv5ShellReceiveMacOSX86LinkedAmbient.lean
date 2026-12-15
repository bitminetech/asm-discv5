import Proofs.Discv5ShellReceiveMacOSX86BindingRun
import Proofs.Discv5ShellReceiveMacOSX86AmbientChild

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

variable {binder : Val}

theorem linked_ambient (h : LinkedRun base stop s xs t) : Ambient s t := by
  induction h with
  | done => exact .refl _
  | next step _ ih =>
    rcases step with localStep | ⟨i,member,importStep⟩
    · obtain ⟨j,live,_,_,_,_,eq⟩ := localStep
      rw [← eq] at ih
      exact (instruction_ambient j _ live).trans ih
    · obtain ⟨_,_,_,site,live,_,_,_,_,rfl⟩ := importStep
      exact (ambient_local _ _ (import_form member site) live).trans ih

theorem action_ambient {a : Action} (h : Perform base exports s a xs t) : Ambient s t := by
  cases h with
  | native => exact ambient_native _ _ _ _
  | endpoint pc entry link done => exact endpoint_ambient done

theorem event_ambient {ev : Binding.Event}
    (h : Series.combine (Perform base exports) (Binding.ResolveEvent base binder exports)
      s ev xs t) : Ambient s t := by
  cases ev with
  | inl => exact action_ambient h
  | inr =>
    obtain ⟨_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem binding_ambient {schedule : List Binding.Event}
    (h : Binding.Run base stop binder exports s xs schedule t) : Ambient s t := by
  induction h with
  | finish run => exact linked_ambient run
  | boundary front action _ ih =>
    exact (linked_ambient front).trans ((event_ambient action).trans ih)

end Discv5.ShellReceive.MacOS.X86_64
