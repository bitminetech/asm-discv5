import Proofs.Discv5SetEndpointRISCV64Patch
import Proofs.Discv5SetEndpointRISCV64NativeObserved
import Proofs.Discv5SetEndpointRISCV64PublicCompleted

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_outside)

theorem physical_write_granted {p : Placement} {s : Machine} {base physical : Address} {e : Event}
    (grants : EventGranted p s base e) (write : PhysicalWrite p e physical) :
    ∃ a, Writable s a ∧ p.physical a = physical := by
  obtain ⟨a,n,i,hit,fit,backing⟩ := write
  refine ⟨a + BitVec.ofNat 64 i,?_,backing⟩
  cases e with
  | caller e => exact (grants.2.2 a n hit i fit).1
  | entrySet e => exact (grants.2.2 a n hit i fit).1
  | storeBE e =>
    cases write : e.write with
    | none => simp [eventWrite,write] at hit
    | some target =>
      simp [eventWrite,write] at hit
      obtain ⟨rfl,rfl⟩ := hit
      have zero : i = 0 := by omega
      subst i
      simpa using (grants.2 target write).1

theorem completed_contexts_disjoint {p q : Placement} {s t x y : Machine} {base other : Address}
    {a b : List Event} (separate : Separate p q s t base other)
    (left : Entry p s base) (right : Entry q t other)
    (doneA : Completed p base s x a) (doneB : Completed q other t y b) :
    ∀ e ∈ a, ∀ f ∈ b, ∀ physical,
      ¬(PhysicalWrite p e physical ∧ PhysicalTouch q f physical) ∧
      ¬(PhysicalWrite q f physical ∧ PhysicalTouch p e physical) := by
  have grantsA := (completed_count_and_grants left doneA).2
  have grantsB := (completed_count_and_grants right doneB).2
  intro e memberE f memberF physical
  constructor
  · rintro ⟨written,addrB,touched,physB⟩
    obtain ⟨addrA,loanA,physA⟩ := physical_write_granted (grantsA e memberE) written
    exact separate.1 _ _ loanA (granted_footprint_protected (grantsB f memberF) touched) (physA.trans physB.symm)
  · rintro ⟨written,addrA,touched,physA⟩
    obtain ⟨addrB,loanB,physB⟩ := physical_write_granted (grantsB f memberF) written
    exact separate.2 _ _ loanB (granted_footprint_protected (grantsA e memberE) touched) (physB.trans physA.symm)

end Discv5.SetEndpoint.RISCV64
