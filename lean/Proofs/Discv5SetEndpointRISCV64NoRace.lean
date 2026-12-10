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

theorem patch_protected_byte {p : Placement} {initial current : Machine} {base peer address : Address}
    {byte : BitVec 8} (outside : PeerOutside p initial base peer)
    (within : Protected initial base address) :
    (view p (patchRAM current peer byte)).byteAt address = (view p current).byteAt address :=
  congrArg (fun value : Option (BitVec 8) => value.getD 0) (patchRAM_outside _ _ _ _
    (fun eq => outside.2 address within (BitVec.eq_of_toNat_eq eq)))

theorem patch_stable {p : Placement} {initial current : Machine} {peer : Address} {byte : BitVec 8}
    (stable : Stable p initial current) (ordinary : p.ordinary peer) :
    Stable p initial (patchRAM current peer byte) :=
  ⟨stable.1.trans ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,stable.2.trans (RAMFrame.insert ordinary byte)⟩

theorem patch_frame {p : Placement} {initial current : Machine} {base peer : Address} {byte : BitVec 8}
    (frame : Frame p initial current) (outside : PeerOutside p initial base peer) :
    Frame p (patchRAM initial peer byte) (patchRAM current peer byte) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact ⟨frame.stable.1.registers,frame.stable.1.tags,frame.stable.1.effects,frame.stable.1.cycles,frame.stable.1.choices⟩
  · exact fun a metadata => (patch_stable frame.stable outside.1).2 a metadata |>.trans ((RAMFrame.insert (s := initial) outside.1 byte a metadata).symm)
  · intro a notOwned
    by_cases eq : a = peer
    · subst a
      simp [patchRAM]
    · have natEq : a.toNat ≠ peer.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      rw [patchRAM_outside _ _ _ _ natEq,patchRAM_outside _ _ _ _ natEq]
      exact frame.outside a notOwned

end Discv5.SetEndpoint.RISCV64
