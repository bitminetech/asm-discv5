import Proofs.Discv5ShellSockaddrRISCV64LinuxNative

namespace Discv5.ShellSockaddr.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

open Discv5.ENREndpoint.RISCV64 (writeRAM)

theorem writeRAM_outside (s : Machine) (base p : Address) (w : Nat) (bytes : BitVec (8 * w))
    (away : ∀ i < w, p ≠ base + BitVec.ofNat 64 i) :
    (writeRAM s base w bytes).mem[p.toNat]? = s.mem[p.toNat]? := by
  unfold writeRAM
  change ((List.range w).foldl _ s.mem)[p.toNat]? = s.mem[p.toNat]?
  have step (idx : Nat) (inside : idx ∈ List.range w) :
      p.toNat ≠ (base + BitVec.ofNat 64 idx).toNat :=
    fun same => away idx (List.mem_range.mp inside) (BitVec.eq_of_toNat_eq same)
  generalize eq : List.range w = indices at step ⊢
  clear eq away
  revert step
  induction indices generalizing s with
  | nil => intro; rfl
  | cons idx rest ih =>
    intro step
    simp only [List.foldl_cons]
    let a := base + BitVec.ofNat 64 idx
    let next : Machine := {s with mem := s.mem.insert a.toNat ((bytes >>> (8 * idx)).setWidth 8)}
    have tail := ih next (fun j member => step j (List.mem_cons_of_mem _ member))
    change _ = _ at tail
    refine tail.trans ?_
    change (s.mem.insert a.toNat ((bytes >>> (8 * idx)).setWidth 8))[p.toNat]? = s.mem[p.toNat]?
    rw [Std.ExtHashMap.getElem?_insert, if_neg (fun same => (step idx (List.mem_cons_self ..)) (beq_iff_eq.mp same).symm)]

theorem storeFrame {place : Placement} {base src dst : Address} {initial s : Machine}
    (platform : LinuxBoundary place base src dst initial) (w : Store)
    (grant : WriteGranted dst (some w)) (p : Address) (outside : ¬Owned place dst p) :
    (w.commit place s).mem[p.toNat]? = s.mem[p.toNat]? := by
  apply writeRAM_outside
  intro i hi eq
  have backing := platform.storeContiguous w.virtual w.width grant.1 grant.2.1 grant.2.2 i hi
  exact outside ⟨w.virtual + BitVec.ofNat 64 i, grant.2.2 i hi, backing.trans eq.symm⟩

theorem effectFrame {place : Placement} {base src dst : Address} {initial s : Machine}
    (platform : LinuxBoundary place base src dst initial) (w : Option Store)
    (grant : WriteGranted dst w) (p : Address) (outside : ¬Owned place dst p) :
    (storeEffect place s w).mem[p.toNat]? = s.mem[p.toNat]? := by
  cases w
  · rfl
  · exact storeFrame platform _ grant p outside

theorem stable_effect {place : Placement} {base src dst : Address} {initial s t : Machine}
    (platform : LinuxBoundary place base src dst initial) (w : Option Store)
    (grant : WriteGranted dst w) (kept : Kept s t) (memory : t.mem = (storeEffect place s w).mem) :
    Stable place base src s t := by
  refine ⟨kept, ?_, ?_⟩
  · intro p outside
    rw [memory]
    exact effectFrame platform w grant p (by
      rintro ⟨v, owned, same⟩
      exact outside (same ▸ platform.ordinaryBacking v (Or.inr owned)))
  · intro v protectedByte
    rw [memory]
    exact effectFrame platform w grant _ (by
      rintro ⟨v', owned, same⟩
      have apart : v' ≠ v := fun eq => platform.protectedSeparate v protectedByte (eq ▸ owned)
      exact platform.noAlias v' v owned (Or.inl protectedByte) apart same)

end Discv5.ShellSockaddr.RISCV64.Linux
