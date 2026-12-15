import Proofs.Discv5ShellReceiveMacOSArm64ArrivalPeer

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api a : Address} {i : Image (BitVec 32)}
    {s t : State} {xs : List Observation} {pending : Bool}


variable {other : Bool} {ys : List Observation} {u : State}

/-- A pointer into a helper cannot also be the external libSystem target. -/
theorem FirstUse.distinct (f : FirstUse (base-Linked.base) binder i s)
    (r : Ready (base-Linked.base) api i s) (outside : ExternalPC base api) : False := by
  have member := (f.mapping.helper 0).1
  have away := outside.2 i r.image _ member
  change api ≠ i.helper + 0#64 + (base-Linked.base) at away
  rw [BitVec.add_zero] at away
  exact away (r.pointer.2.symm.trans f.pointer.2)

theorem SlotState.unique (h : SlotState base binder api i s pending)
    (k : SlotState base binder api i s other) (outside : ExternalPC base api) : pending = other := by
  cases h with
  | bound r =>
    cases k with
    | bound => rfl
    | lazyBind f => exact (f.distinct r outside).elim
  | lazyBind f =>
    cases k with
    | bound r => exact (f.distinct r outside).elim
    | lazyBind => rfl

theorem Transfer.unique (h : Transfer base stop binder api i pending s xs t)
    (k : Transfer base stop binder api i pending s ys u)
    (loader : ExternalPC base binder) (left : ExternalPC base t.pc) (right : ExternalPC base u.pc) :
    xs = ys ∧ t = u := by
  cases pending with
  | false => exact LinkedRun.unique h k left right
  | true =>
    change Handoff base stop binder api i s xs t at h
    change Handoff base stop binder api i s ys u at k
    obtain ⟨w,p,_,first,_,rfl⟩ := h
    obtain ⟨z,q,_,second,_,rfl⟩ := k
    have ends : ExternalPC base w.pc := first.executing.symm ▸ loader
    have done : ExternalPC base z.pc := second.executing.symm ▸ loader
    obtain ⟨rfl,rfl⟩ := LinkedRun.unique p q ends done
    exact ⟨rfl,rfl⟩

theorem SlotState.determined (h : SlotState base binder api i s pending)
    (k : SlotState base binder api i s other) (loader : ExternalPC base binder)
    (outside : ExternalPC base api) (alt : Transfer base stop binder api i other s ys u)
    (last : u.pc = api) :
    other = pending ∧ ys = route base i s pending ∧ u = arrival base binder api i s pending := by
  obtain rfl := k.unique h outside
  obtain ⟨run,pc,_⟩ := h.enter stop
  exact ⟨rfl,alt.unique run loader (last.symm ▸ outside) (pc.symm ▸ outside)⟩

end Binding

end Discv5.ShellReceive.MacOS.ARM64
