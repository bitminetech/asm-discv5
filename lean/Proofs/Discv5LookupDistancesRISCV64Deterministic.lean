import Proofs.Discv5LookupDistancesRISCV64Call

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement)

private theorem site_offsets_unique : (sites.map (·.offset)).Nodup := by decide +kernel

private theorem same_offset {a b : Site} (aMem : a ∈ sites) (bMem : b ∈ sites)
    (same : a.offset = b.offset) : a = b := by
  have pair := List.pairwise_map.mp site_offsets_unique
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp bMem
  have distinct := List.pairwise_iff_getElem.mp pair
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have different := distinct i j hi hj lt
    rw [atI, atJ] at different
    exact (different same).elim
  · subst j
    exact atI.symm.trans atJ
  · have different := distinct j i hj hi gt
    rw [atI, atJ] at different
    exact (different same.symm).elim

theorem target_outside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ¬ (callerCode base).Contains (target base) := by
  intro caller
  have child : (calleeCode base).Contains (target base) := by
    change (target base).toNat ≤ (target base).toNat ∧ (target base).toNat < (target base).toNat + 64
    omega
  exact entry.codeApart _ child caller

theorem site_within {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {site : Site}
    (member : site ∈ sites) : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by
  have span := body_span entry.callerValid (off := site.offset) (width := 1)
    (by have := (geometry member).2.2; omega) 0 (by decide)
  simpa using span

theorem BodyReplay.deterministic {p : Placement} {initial : Machine} {base dest : Address}
    (entry : Entry p initial base) (outside : ¬ (callerCode base).Contains dest)
    {s t u : Machine} {a b : List Access}
    (left : BodyReplay base (link initial) s a t) (right : BodyReplay base (link initial) s b u)
    (lt : t.regs.get? .PC = some dest) (rt : u.regs.get? .PC = some dest) : t = u ∧ a = b := by
  induction left generalizing u b with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next site ok pc _ _ _ _ _ =>
      have eq := Option.some.inj (pc.symm.trans lt)
      exact (outside (eq ▸ site_within entry ok)).elim
  | next site ok pc _ _ _ effect _ ih =>
    cases right with
    | done =>
      have eq := Option.some.inj (pc.symm.trans rt)
      exact (outside (eq ▸ site_within entry ok)).elim
    | next other otherOk otherPc _ _ _ otherEffect rest =>
      have addresses := Option.some.inj (pc.symm.trans otherPc)
      have indexes := (BitVec.add_right_inj base).mp addresses
      have numbers := congrArg BitVec.toNat indexes
      simp only [BitVec.toNat_ofNat] at numbers
      rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by have := (geometry ok).2.2; omega),
        Nat.mod_eq_of_lt (show other.offset < 2^64 by have := (geometry otherOk).2.2; omega)] at numbers
      have same := same_offset ok otherOk numbers
      subst other
      have sameTarget := effect.symm.trans otherEffect
      cases sameTarget
      obtain ⟨stateEq, traceEq⟩ := ih rest lt rt
      exact ⟨stateEq, congrArg (_ :: ·) traceEq⟩

end Discv5.LookupDistances.RISCV64
