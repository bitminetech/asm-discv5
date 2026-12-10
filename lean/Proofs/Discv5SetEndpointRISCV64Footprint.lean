import Proofs.Discv5SetEndpointRISCV64StackGeometry

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem granted_footprint_protected {p : Placement} {s : Machine} {base a : Address} {e : Event}
    (granted : EventGranted p s base e) (foot : EventFootprint e a) : Protected s base a := by
  cases e with
  | caller x =>
    rcases foot with ⟨g,hg,i,hi,rfl⟩ | ⟨addr,n,h,i,hi,rfl⟩ | ⟨addr,n,h,i,hi,rfl⟩
    · exact .inl (granted.1 g hg i hi).1
    · exact .inr (.inl (granted.2.1 addr n h i hi).1)
    · exact .inr (.inr (granted.2.2 addr n h i hi).1)
  | entrySet x =>
    rcases foot with ⟨g,hg,i,hi,rfl⟩ | ⟨addr,n,h,i,hi,rfl⟩ | ⟨addr,n,h,i,hi,rfl⟩
    · exact .inl (granted.1 g hg i hi).1
    · exact .inr (.inl (granted.2.1 addr n h i hi).1)
    · exact .inr (.inr (granted.2.2 addr n h i hi).1)
  | storeBE x =>
    rcases foot with ⟨g,hg,i,hi,rfl⟩ | ⟨addr,n,h,i,hi,rfl⟩ | ⟨addr,n,h,i,hi,rfl⟩
    · exact .inl (granted.1 g hg i hi).1
    · contradiction
    · cases hw : x.write with
      | none => simp [eventWrite,hw] at h
      | some target =>
        simp [eventWrite,hw] at h
        obtain ⟨rfl,rfl⟩ := h
        have zero : i = 0 := by omega
        subst i
        simpa using (show Protected s base target from .inr (.inr (granted.2 target hw).1))

theorem granted_trace_no_conflict {p : Placement} {s : Machine} {base peer : Address} {trace : List Event}
    (grants : ∀ e ∈ trace, EventGranted p s base e)
    (away : ∀ a, Protected s base a → p.physical a ≠ peer) :
    ∀ e ∈ trace, ∀ a, EventFootprint e a → p.physical a ≠ peer := by
  intro e member a foot
  exact away a (granted_footprint_protected (grants e member) foot)

end Discv5.SetEndpoint.RISCV64
