import Proofs.Discv5ShellReceiveMacOSArm64FirstReply
import Proofs.Discv5ShellReceiveMacOSCombinedSeries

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

namespace Binding

abbrev Event := Action ⊕ (Image (BitVec 32) × Address)

/-- The binder is a separate external action. Its input is the parcel
produced by the helper and its only target is the export for this image. -/
def ResolveEvent (base binder : Address) (exports : String → Address) (s : State)
    (parcel : Image (BitVec 32) × Address) (trace : List Observation) (t : State) : Prop :=
  let i := parcel.1
  s.sp = parcel.2 ∧ i ∈ armImages ∧ i.eager = false ∧ trace = [] ∧
    s.status = .Running ∧ BinderEntry (base-Linked.base) binder i s ∧
    s.mem.canWrite (i.pointerSlot+(base-Linked.base)) 8 = true ∧
    t = binderReturn (base-Linked.base) (exports i.symbol) i s

abbrev Run (base stop binder : Address) (exports : String → Address) :=
  Series (LinkedStep base stop)
    (Series.combine (Perform base exports) (ResolveEvent base binder exports))

def events (i : Image (BitVec 32)) (parcel : Address) (pending : Bool) : List Event :=
  if pending then [.inr (i,parcel)] else []

variable {base stop binder : Address} {exports : String → Address} {s t u : State}
    {xs ys : List Observation}
    {i : Image (BitVec 32)} {pending : Bool} {schedule : List Event}

theorem rules (loader : ExternalPC base binder) (layout : ExportLayout base exports) :
    Series.Rules (LinkedStep base stop)
      (Series.combine (Perform base exports) (ResolveEvent base binder exports)) := by
  apply (replay_rules layout).combine
  refine ⟨linked_unique,?_,?_⟩
  · intro v j path w h
    obtain ⟨_,_,_,_,_,entry,_⟩ := h
    exact ExternalPC.outside (show ExternalPC base v.pc from entry.executing.symm ▸ loader)
  · intro v j first second w z h k
    obtain ⟨_,_,_,rfl,_,_,_,rfl⟩ := h
    obtain ⟨_,_,_,rfl,_,_,_,rfl⟩ := k
    exact ⟨rfl,rfl⟩

theorem Transfer.run (h : Transfer base stop binder (exports i.symbol) i pending s xs t)
    (member : i ∈ armImages) (lazy : pending = true → i.eager = false) :
    Run base stop binder exports s xs (events i (t.sp-16) pending) t := by
  cases pending with
  | false => exact .finish h
  | true =>
    change Handoff base stop binder (exports i.symbol) i s xs t at h
    obtain ⟨w,path,entry⟩ := h
    have pos : w.sp = t.sp-16 := by
      rw [entry.2.2.2]
      exact (BitVec.add_sub_cancel w.sp 16).symm
    exact Series.rightEvent (extra := ResolveEvent base binder exports) (e := (i,t.sp-16))
      ⟨pos,member,lazy rfl,rfl,entry⟩ path

theorem Run.reply {a : Action} (h : Run base stop binder exports s xs schedule t)
    (reply : Perform base exports t a [] u) :
    Run base stop binder exports s xs (schedule ++ [.inl a]) u := by
  simpa only [List.append_nil] using Series.leftEvent h reply

end Binding

end Discv5.ShellReceive.MacOS.ARM64
