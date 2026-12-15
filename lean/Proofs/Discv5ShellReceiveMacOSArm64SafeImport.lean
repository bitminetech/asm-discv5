import Proofs.Discv5ShellReceiveMacOSArm64CopyoutFrame
import Proofs.Discv5ShellReceiveMacOSArm64PerformAccess
import Proofs.Discv5ShellReceiveMacOSArm64PhysicalPeer
import Proofs.Discv5ShellReceiveMacOSArm64ArrivalPeer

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

open Discv5.ShellNow.ARM64.System (sitePC)


namespace Timer

def SafeAccess (watch : Address → Prop) (o : Observation) := ∀ a, watch a → Independent a o

def SafeBoundary (watch : Address → Prop) (base : Address) (ev : Binding.Event) :=
  ∀ a, watch a → Binding.EventFree base a ev

/-- Separation of protected memory from stub code, slots, helper records
and both possible scratch frames. The nested frame is used by free. -/
structure ImportSeparation (watch : Address → Prop) (base stack : Address) : Prop where
  ordinary : ∀ a, watch a → ∀ i ∈ armImages, Binding.FirstApart (base-Linked.base) stack i a
  nested : ∀ a, watch a → ∀ i ∈ armImages, Binding.FirstApart (base-Linked.base) (stack-16) i a

variable {watch : Address → Prop} {stack : Address} {base : Address} {s : State} {i : Image (BitVec 32)} {pending : Bool}

theorem safe_route (safe : ∀ a, watch a → Binding.FirstApart (base-Linked.base) stack i a)
    (pos : s.sp = stack) :
    ∀ o ∈ Binding.route base i s pending, SafeAccess watch o := by
  intro o m a h
  have sep : Binding.RouteApart base i s pending a := by
    unfold Binding.RouteApart
    rw [pos]
    split
    · exact safe a h
    · exact (safe a h).toStubApart
  exact sep.safe o m

theorem safe_resolve (safe : ∀ a, watch a → Binding.FirstApart (base-Linked.base) stack i a) :
    ∀ e ∈ Binding.events i (stack-16) pending, SafeBoundary watch base e := by
  intro e m a h
  unfold Binding.events at m
  split at m
  · obtain rfl := List.mem_singleton.mp m
    have sep := safe a h
    refine ⟨sep.slot,?_,?_⟩
    · exact fun j hj => sep.parcel j (by omega)
    · exact sep.parcel.subspan 8 8 (by decide)
  · contradiction

end Timer

end Discv5.ShellReceive.MacOS.ARM64
