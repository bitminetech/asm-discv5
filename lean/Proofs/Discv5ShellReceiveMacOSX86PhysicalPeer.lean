import Proofs.Discv5ShellReceiveMacOSX86PhysicalStart
import Proofs.Discv5ShellReceiveMacOSSeriesCommute

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSend.X86_64.Linux (patch_readN patch_writeN)

namespace Binding

variable {a binder : Val} {schedule : List Event}

def changeEvent (a : Val) (b : BitVec 8) : Event → Event
  | .inl act => .inl (act.patchAt a b)
  | .inr parcel => .inr parcel

def EventFree (base a : Val) : Event → Prop
  | .inl act => act.apart base a
  | .inr (i,p) =>
    WordApart (rebaseAddress base i.pointerSlot) a ∧ WordApart p a ∧ WordApart (p+8) a

theorem ResolveEvent.commute {parcel : Image UInt8 × Val}
    (h : ResolveEvent base binder exports s parcel xs t)
    (safe : EventFree base a (.inr parcel)) (b : BitVec 8) :
    ResolveEvent base binder exports (patch s a b) parcel xs (patch t a b) := by
  obtain ⟨i,p⟩ := parcel
  obtain ⟨rfl,member,lazy,rfl,entry,rfl⟩ := h
  obtain ⟨slot,left,right⟩ := safe
  refine ⟨rfl,member,lazy,rfl,⟨entry.executing,entry.live,?_,?_⟩,?_⟩
  · exact (patch_readN _ _ _ b 8 left).trans entry.cookie
  · exact (patch_readN _ _ _ b 8 right).trans entry.index
  · simp only [patch,binderReturn,resolveSlot,Mem.writeSize,Size.bytes,
      patch_writeN _ _ _ (exports i.symbol) b 8 slot]

abbrev PartialRun (base stop binder : Val) (exports : String → Val) :=
  Initial (LinkedStep base stop)
    (Series.combine (Perform base exports) (ResolveEvent base binder exports)) (ChildPrefix base)

theorem peer_rule (base stop binder : Val) (exports : String → Val) (a : Val) (b : BitVec 8) :
    Series.Transfer (LinkedStep base stop)
      (Series.combine (Perform base exports) (ResolveEvent base binder exports))
      (ChildPrefix base) (fun s => patch s a b) (changeEvent a b) (Independent a) (EventFree base a) := by
  refine ⟨fun run safe => LinkedRun.commute run b safe,?_,?_⟩
  · intro w e path v h safe
    cases e with
    | inl act => exact Perform.commute (act := act) h b safe
    | inr parcel => exact ResolveEvent.commute (parcel := parcel) h safe b
  intro w e path v h safe n fit
  cases e with
  | inl act => exact Perform.take_commutes (act := act) h b safe n fit
  | inr parcel =>
    have empty : path = [] := h.2.2.2.1
    simp [empty] at fit

theorem Run.peer (h : Run base stop binder exports s xs schedule t)
    (safe : ∀ o ∈ xs, Independent a o) (away : ∀ e ∈ schedule, EventFree base a e)
    (b : BitVec 8) :
    Run base stop binder exports (patch s a b) xs (schedule.map (changeEvent a b)) (patch t a b) ∧
    ∀ n, ∃ v, PartialRun base stop binder exports s (xs.take n) v ∧
      PartialRun base stop binder exports (patch s a b) (xs.take n) (patch v a b) := by
  have rule := peer_rule base stop binder exports a b
  exact ⟨rule.commutes h safe away,Series.take_commutes rule h safe away⟩

end Binding

end Discv5.ShellReceive.MacOS.X86_64
