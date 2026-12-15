import Proofs.Discv5ShellReceiveMacOSX86FirstReply
import Proofs.Discv5ShellReceiveMacOSCombinedSeries

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Binding

abbrev Event := Action ⊕ (Image UInt8 × Val)

/-- The binder is a separate external action. Its input is the parcel
produced by the helper and its only target is the export for this image. -/
def ResolveEvent (base binder : Val) (exports : String → Val) (s : Cpu)
    (parcel : Image UInt8 × Val) (trace : List Access) (t : Cpu) : Prop :=
  let i := parcel.1
  s.regs.rsp = parcel.2 ∧ i ∈ intelImages ∧ i.eager = false ∧ trace = [] ∧
    BinderEntry base binder i s ∧
    t = binderReturn base (exports i.symbol) i s

abbrev Run (base stop binder : Val) (exports : String → Val) :=
  Series (LinkedStep base stop)
    (Series.combine (Perform base exports) (ResolveEvent base binder exports))

def events (i : Image UInt8) (parcel : Val) (pending : Bool) : List Event :=
  if pending then [.inr (i,parcel)] else []

variable {binder : Val}
    {i : Image UInt8} {pending : Bool} {schedule : List Event}

theorem rules (loader : ExternalPC base binder) (layout : ExportLayout base exports) :
    Series.Rules (LinkedStep base stop)
      (Series.combine (Perform base exports) (ResolveEvent base binder exports)) := by
  apply (replay_rules layout).combine
  refine ⟨linked_unique,?_,?_⟩
  · intro v j path w h
    obtain ⟨_,_,_,_,entry,_⟩ := h
    exact ExternalPC.outside (show ExternalPC base v.rip from entry.executing.symm ▸ loader)
  · intro v j first second w z h k
    obtain ⟨_,_,_,rfl,_,rfl⟩ := h
    obtain ⟨_,_,_,rfl,_,rfl⟩ := k
    exact ⟨rfl,rfl⟩

theorem Transfer.run (h : Transfer base stop binder (exports i.symbol) i pending s xs t)
    (member : i ∈ intelImages) (lazy : pending = true → i.eager = false) :
    Run base stop binder exports s xs (events i (t.regs.rsp-16) pending) t := by
  cases pending with
  | false => exact .finish h
  | true =>
    change Handoff base stop binder (exports i.symbol) i s xs t at h
    obtain ⟨w,path,entry⟩ := h
    have pos : w.regs.rsp = t.regs.rsp-16 := by
      rw [entry.2]
      exact (BitVec.add_sub_cancel w.regs.rsp 16).symm
    exact Series.rightEvent (extra := ResolveEvent base binder exports) (e := (i,t.regs.rsp-16))
      ⟨pos,member,lazy rfl,rfl,entry⟩ path

theorem Run.reply {a : Action} (h : Run base stop binder exports s xs schedule t)
    (reply : Perform base exports t a [] u) :
    Run base stop binder exports s xs (schedule ++ [.inl a]) u := by
  simpa only [List.append_nil] using Series.leftEvent h reply

end Binding

end Discv5.ShellReceive.MacOS.X86_64
