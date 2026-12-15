import Proofs.Discv5ShellReceiveMacOSArm64PhysicalStart
import Proofs.Discv5ShellReceiveMacOSSeriesCommute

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
variable {s t : State} {base stop : Address} {exports : String → Address} {xs : List Observation}
variable {a binder : Address} {schedule : List Event}

def changeEvent (a : Address) (b : BitVec 8) : Event → Event
  | .inl act => .inl (act.patchAt a b)
  | .inr parcel => .inr parcel

def EventFree (base a : Address) : Event → Prop
  | .inl act => act.apart base a
  | .inr (i,p) =>
    Apart a (i.pointerSlot+(base-Linked.base)) 8 ∧ Apart a p 8 ∧ Apart a (p+8) 8

theorem ResolveEvent.commute {parcel : Image (BitVec 32) × Address}
    (h : ResolveEvent base binder exports s parcel xs t)
    (safe : EventFree base a (.inr parcel)) (b : BitVec 8) :
    ResolveEvent base binder exports (patch s a b) parcel xs (patch t a b) := by
  obtain ⟨i,p⟩ := parcel
  obtain ⟨rfl,member,lazy,rfl,live,entry,writable,rfl⟩ := h
  obtain ⟨slot,left,right⟩ := safe
  refine ⟨rfl,member,lazy,rfl,live,⟨entry.executing,?_,?_⟩,?_,?_⟩
  · exact (patch_read64 _ _ _ b left).trans entry.index
  · exact (patch_read64 _ _ _ b right).trans entry.cookie
  · exact (patch_allPerm _ _ _ b _ _).trans writable
  · unfold binderReturn
    simp only [patch,State.setMem,State.setPC,State.writeReg64,patch_write64 _ _ _ b (exports i.symbol) slot]

abbrev PartialRun (base stop binder : Address) (exports : String → Address) :=
  Initial (LinkedStep base stop)
    (Series.combine (Perform base exports) (ResolveEvent base binder exports)) (ChildPrefix base)

theorem peer_rule (base stop binder : Address) (exports : String → Address) (a : Address) (b : BitVec 8) :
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

end Discv5.ShellReceive.MacOS.ARM64
