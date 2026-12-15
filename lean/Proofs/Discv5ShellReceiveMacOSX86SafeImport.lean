import Proofs.Discv5ShellReceiveMacOSX86PerformAccess
import Proofs.Discv5ShellReceiveMacOSX86PhysicalPeer
import Proofs.Discv5ShellReceiveMacOSX86ArrivalPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports


namespace Timer

def SafeAccess (watch : Val → Prop) (o : Access) := ∀ a, watch a → Independent a o

def SafeBoundary (watch : Val → Prop) (base : Val) (ev : Binding.Event) :=
  ∀ a, watch a → Binding.EventFree base a ev

/-- Separation of protected memory from stub code, slots, helper records
and both possible scratch frames. The nested frame is used by free. -/
structure ImportSeparation (watch : Val → Prop) (base stack : Val) : Prop where
  ordinary : ∀ a, watch a → ∀ i ∈ intelImages, Binding.FirstApart base stack i a
  nested : ∀ a, watch a → ∀ i ∈ intelImages, Binding.FirstApart base (stack-16) i a
  link : ∀ a, watch a → WordApart stack a
  extra : ∀ a, watch a → WordApart (stack+8) a
  inner : ∀ a, watch a → WordApart (stack-16) a

variable {watch : Val → Prop} {stack : Val} {i : Image (UInt8)} {pending : Bool}

theorem safe_route (safe : ∀ a, watch a → Binding.FirstApart base stack i a)
    (pos : s.regs.rsp = stack) :
    ∀ o ∈ Binding.route base i s pending, SafeAccess watch o := by
  intro o m a h
  have sep : Binding.RouteApart base i s pending a := by
    unfold Binding.RouteApart
    rw [pos]
    split
    · exact safe a h
    · exact (safe a h).toStubApart
  exact sep.safe o m

theorem safe_resolve (safe : ∀ a, watch a → Binding.FirstApart base stack i a) :
    ∀ e ∈ Binding.events i (stack-16) pending, SafeBoundary watch base e := by
  intro e m a h
  unfold Binding.events at m
  split at m
  · obtain rfl := List.mem_singleton.mp m
    have sep := safe a h
    refine ⟨sep.slot,sep.cookie,?_⟩
    rw [show stack-16+8 = stack-8 from by rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl]
    exact sep.index
  · contradiction

end Timer

end Discv5.ShellReceive.MacOS.X86_64
