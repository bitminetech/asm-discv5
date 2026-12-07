import Proofs.Discv5ActionRISCV64Return
import Requirements.Discv5ActionRISCV64
import Proofs.Discv5ZeroRISCV64Concurrency

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access pushState push_mem savedGpr stackPointer)

set_option maxRecDepth 13000
set_option maxHeartbeats 1300000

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

theorem target_outside {p : Placement} {s : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base) :
    ¬ (callerCode base).Contains (target base) := by
  intro caller
  have child : (calleeCode base).Contains (target base) := by
    change (target base).toNat ≤ (target base).toNat ∧ (target base).toNat < (target base).toNat + 16
    omega
  exact entry.codeApart _ child caller

theorem site_within {p : Placement} {s : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base) {site : Site}
    (member : site ∈ sites) : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by
  have span := body_span entry.callerValid (off := site.offset) (width := 1)
    (by have := (geometry member).2.2; omega) 0 (by decide)
  simpa using span

theorem Replay.deterministic {p : Placement} {initial : Machine} {base : Address} {extent : Nat}
    (_entry : Entry p extent initial base) {s t u : Machine} {a b : List Access}
    (left : Replay base (link initial) s a t) (right : Replay base (link initial) s b u)
    (outLeft : ∀ site ∈ sites, t.regs.get? .PC ≠ some (base + BitVec.ofNat 64 site.offset))
    (outRight : ∀ site ∈ sites, u.regs.get? .PC ≠ some (base + BitVec.ofNat 64 site.offset)) :
    t = u ∧ a = b := by
  induction left generalizing u b with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next site ok pc _ _ _ _ _ =>
      exact (outLeft site ok pc).elim
  | next site ok pc _ _ _ effect _ ih =>
    cases right with
    | done =>
      exact (outRight site ok pc).elim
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
      obtain ⟨stateEq, traceEq⟩ := ih rest outLeft outRight
      exact ⟨stateEq, congrArg (_ :: ·) traceEq⟩

theorem outside_pc {p : Placement} {extent : Nat} {s u : Machine} {base targetPC : Address}
    (entry : Entry p extent s base) (there : u.regs.get? .PC = some targetPC)
    (outside : ¬ (callerCode base).Contains targetPC) :
    ∀ site ∈ sites, u.regs.get? .PC ≠ some (base + BitVec.ofNat 64 site.offset) := by
  intro site member eq
  exact outside ((Option.some.inj (eq.symm.trans there)) ▸ site_within entry member)

theorem Completed.unique {p : Placement} {extent : Nat} {s t u : Machine} {base : Address} {a b : Transcript}
    (entry : Entry p extent s base) (left : Completed base s t a) (right : Completed base s u b) :
    t = u ∧ a = b := by
  have outer {m : Machine} (there : m.regs.get? .PC = some (link s)) :=
    outside_pc entry there (fun h => entry.linkApart.1 (.inl h))
  have inner {m : Machine} (there : m.regs.get? .PC = some (target base)) :=
    outside_pc entry there (target_outside entry)
  have apart : link s ≠ target base := by
    intro eq
    have contained : (calleeCode base).Contains (target base) := by
      change (target base).toNat ≤ (target base).toNat ∧ (target base).toNat < (target base).toNat + 16
      omega
    exact entry.linkApart.1 (.inr (eq.symm ▸ contained))
  cases left with
  | rejected bodyL stopL =>
    cases right with
    | rejected bodyR stopR =>
      obtain ⟨state, trace⟩ := Replay.deterministic entry bodyL bodyR (outer stopL) (outer stopR)
      exact ⟨state, congrArg Transcript.rejected trace⟩
    | appended headR callR _ _ _ _ =>
      have equal := (Replay.deterministic entry bodyL headR (outer stopL) (inner callR)).1
      exact (apart (Option.some.inj ((equal ▸ stopL).symm.trans callR))).elim
  | appended headL callL _ zeroL tailL stopL =>
    cases right with
    | rejected bodyR stopR =>
      have equal := (Replay.deterministic entry headL bodyR (inner callL) (outer stopR)).1
      exact (apart (Option.some.inj (stopR.symm.trans (equal ▸ callL)))).elim
    | appended headR callR _ zeroR tailR stopR =>
      obtain ⟨rfl, before⟩ := Replay.deterministic entry headL headR (inner callL) (inner callR)
      obtain ⟨rfl, zero⟩ := zeroL.1.unique zeroR.1 zeroL.2 zeroR.2
      obtain ⟨afterState, afterTrace⟩ := Replay.deterministic entry tailL tailR (outer stopL) (outer stopR)
      exact ⟨afterState, by rw [before, zero, afterTrace]⟩

end Discv5.Action.RISCV64
