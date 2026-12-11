import ImportedProofs.Discv5HashX86_64.Peer

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess DataByte ObservedByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

def AllowedEvent (scope : BorrowScope) (e : Event) : Prop :=
  CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

theorem owned_event {scope : BorrowScope} {pc : Val} {i : Instr} {data : List DataAccess}
    (code : ∀ j < i.len, scope.protected (pc + BitVec.ofNat 64 j))
    (read : ∀ p, ObservedByte data false p → scope.protected p)
    (write : ∀ p, ObservedByte data true p → scope.exclusive p) :
    AllowedEvent scope (pc, i, data) := by
  refine ⟨?_, write, fun _ => id, fun _ => id⟩
  rintro p (⟨j, inside, rfl⟩ | seen)
  · exact code j inside
  · exact read p seen

theorem site_grant {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) {off width : Nat}
    (site : off + width ≤ extent) {j : Nat} (within : j < width) :
    (scope s n base sha keccak).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inr (.inr (.inl (caller_region_contains_offset _ regions.codeValid _ (by change off+j < extent; omega)))))

theorem stack_grant {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) {off width : Nat}
    (site : off + width ≤ 392) {j : Nat} (within : j < width) :
    (scope s n base sha keccak).exclusive (localBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Or.inl ∘ locals_inside regions.stackBelow
  exact caller_region_contains_offset _ (local_valid s regions.stackBelow) _ (by change off+j < 392; omega)

theorem data_grant {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) {off : Nat} (within : off < n) :
    (scope s n base sha keccak).protected (s.regs.get .rdi + BitVec.ofNat 64 off) :=
  .inl (.inl (caller_region_contains_offset _ regions.inputValid _ within))

theorem quiet_owned {base sha keccak : Val} {s : Cpu} {n : Nat} {off : Nat} {i : Instr}
    (regions : WrapperRegions base sha keccak s n) (site : off + i.len ≤ extent) :
    AllowedEvent (scope s n base sha keccak) (base + BitVec.ofNat 64 off, i, []) :=
  owned_event (fun _ within => site_grant regions site within)
    (by intro p h; obtain ⟨a,no,_,_⟩ := h; cases no)
    (by intro p h; obtain ⟨a,no,_,_⟩ := h; cases no)

theorem stack_write_owned {base sha keccak : Val} {s : Cpu} {n : Nat} {off stackOff width : Nat} {i : Instr}
    (regions : WrapperRegions base sha keccak s n) (site : off + i.len ≤ extent)
    (write : stackOff + width ≤ 392) :
    AllowedEvent (scope s n base sha keccak)
      (base + BitVec.ofNat 64 off, i, [⟨true, localBase s + BitVec.ofNat 64 stackOff, width⟩]) := by
  apply owned_event (fun _ within => site_grant regions site within)
  · rintro p ⟨a, member, direction, _⟩
    obtain rfl : a = ⟨true, localBase s + BitVec.ofNat 64 stackOff, width⟩ := List.mem_singleton.mp member
    contradiction
  · rintro p ⟨a, member, _, j, within, eq⟩
    obtain rfl : a = ⟨true, localBase s + BitVec.ofNat 64 stackOff, width⟩ := List.mem_singleton.mp member
    rw [eq]
    exact stack_grant regions write within

theorem stack_read_owned {base sha keccak : Val} {s : Cpu} {n : Nat} {off stackOff width : Nat} {i : Instr}
    (regions : WrapperRegions base sha keccak s n) (site : off + i.len ≤ extent)
    (read : stackOff + width ≤ 392) :
    AllowedEvent (scope s n base sha keccak)
      (base + BitVec.ofNat 64 off, i, [⟨false, localBase s + BitVec.ofNat 64 stackOff, width⟩]) := by
  apply owned_event (fun _ within => site_grant regions site within)
  · rintro p ⟨a, member, _, j, within, eq⟩
    obtain rfl : a = ⟨false, localBase s + BitVec.ofNat 64 stackOff, width⟩ := List.mem_singleton.mp member
    rw [eq]
    exact .inr (stack_grant regions read within)
  · rintro p ⟨a, member, direction, _⟩
    obtain rfl : a = ⟨false, localBase s + BitVec.ofNat 64 stackOff, width⟩ := List.mem_singleton.mp member
    contradiction

theorem LocalPath.append {base : Val} {s mid out : Cpu} {x y : List Event}
    (a : LocalPath base s x mid) (b : LocalPath base mid y out) :
    LocalPath base s (x ++ y) out := by
  induction a with
  | done => exact b
  | step live df supported fetched observed _ ih =>
    exact .step live df supported fetched observed (ih b)

theorem append_owned {scope : BorrowScope} {left right : List Event}
    (a : ∀ e ∈ left, AllowedEvent scope e) (b : ∀ e ∈ right, AllowedEvent scope e) :
    ∀ e ∈ left ++ right, AllowedEvent scope e :=
  fun _ member => (List.mem_append.mp member).elim (a _) (b _)

end Discv5.Hash.X86_64
