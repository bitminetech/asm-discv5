import Proofs.Discv5CandidateFindRISCV64Call

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement)

theorem same_site {ss : List Site} (distinct : (ss.map (·.offset)).Nodup) {a b : Site}
    (aMem : a ∈ ss) (bMem : b ∈ ss) (same : a.offset = b.offset) : a = b := by
  have pair := List.pairwise_map.mp distinct
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp bMem
  have unique := List.pairwise_iff_getElem.mp pair
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have different := unique i j hi hj lt
    rw [atI, atJ] at different
    exact (different same).elim
  · subst j
    exact atI.symm.trans atJ
  · have different := unique j i hj hi gt
    rw [atI, atJ] at different
    exact (different same.symm).elim

theorem same_offset {base : Address} {a b : Site}
    (aSmall : a.offset < 2^64) (bSmall : b.offset < 2^64)
    (same : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a.offset = b.offset := by
  have value := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aSmall, Nat.mod_eq_of_lt bSmall] using value

private theorem same_child_site {ss : List Discv5.LoadBE.RISCV64.Site} (distinct : (ss.map (·.offset)).Nodup) {a b : Discv5.LoadBE.RISCV64.Site}
    (aMem : a ∈ ss) (bMem : b ∈ ss) (same : a.offset = b.offset) : a = b := by
  have pair := List.pairwise_map.mp distinct
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp bMem
  have unique := List.pairwise_iff_getElem.mp pair
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have different := unique i j hi hj lt
    rw [atI, atJ] at different
    exact (different same).elim
  · subst j
    exact atI.symm.trans atJ
  · have different := unique j i hj hi gt
    rw [atI, atJ] at different
    exact (different same.symm).elim

private theorem same_child_offset {base : Address} {a b : Discv5.LoadBE.RISCV64.Site}
    (aSmall : a.offset < 2^64) (bSmall : b.offset < 2^64)
    (same : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a.offset = b.offset := by
  have value := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aSmall, Nat.mod_eq_of_lt bSmall] using value

theorem site_within {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {site : Site}
    (member : site ∈ sites) : (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by
  have span := body_span entry.callerValid (off := site.offset) (width := 1)
    (by have := (geometry member).2.2; omega) 0 (by decide)
  simpa using span

private theorem resume_outside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites, resume base ≠ target base + BitVec.ofNat 64 site.offset := by
  intro site member eq
  have caller : (callerCode base).Contains (resume base) := by
    simpa [resume] using body_span entry.callerValid (off := 68) (width := 1) (by decide) 0 (by decide)
  have limit := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
  change site.offset + 4 ≤ 36 at limit
  have callee : (calleeCode base).Contains (target base + BitVec.ofNat 64 site.offset) := by
    have h := address_span entry.calleeValid (off := site.offset) (width := 1) (by change site.offset + 1 ≤ 36; omega) 0 (by decide)
    simpa [calleeCode] using h
  exact entry.codeApart _ callee (eq ▸ caller)

theorem child_unique {p : Placement} {initial s t u : Machine} {base : Address}
    {a b : List Discv5.Model.ByteEqual.RISCV64.Observation} (entry : Entry p initial base)
    (atEntry : s.regs.get? .PC = some (target base))
    (left : Discv5.Requirements.ByteEqual.RISCV64.Completed s t a)
    (right : Discv5.Requirements.ByteEqual.RISCV64.Completed s u b)
    (lt : t.regs.get? .PC = some (resume base)) (rt : u.regs.get? .PC = some (resume base)) :
    a = b ∧ t = u := by
  have distinct : (Discv5.Model.ByteEqual.RISCV64.sites.map (·.offset)).Nodup := by decide +kernel
  have bounded {site : Discv5.LoadBE.RISCV64.Site} (h : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) : site.offset < 2^64 := by
    have limit := (Discv5.Model.ByteEqual.RISCV64.site_bounds h).1
    change site.offset + 4 ≤ 36 at limit
    omega
  have pc : Discv5.Model.ByteEqual.RISCV64.pc s = target base := by
    simp [Discv5.Model.ByteEqual.RISCV64.pc, atEntry]
  have first := left.1
  have second := right.1
  rw [pc] at first second
  clear left right atEntry pc
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site ok atPC => exact (resume_outside entry site ok (Option.some.inj (lt.symm.trans atPC))).elim
  | next site ok here _ _ step _ ih =>
    cases second with
    | done => exact (resume_outside entry site ok (Option.some.inj (rt.symm.trans here))).elim
    | next other otherOk otherPC _ _ otherStep next =>
      have eq := same_child_site distinct ok otherOk (same_child_offset (bounded ok) (bounded otherOk) (Option.some.inj (here.symm.trans otherPC)))
      subst other
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨traceEq, finalEq⟩ := ih lt rt next
      exact ⟨congrArg (_ :: ·) traceEq, finalEq⟩

theorem Replay.match_prefix {p : Placement} {initial s t u : Machine} {base : Address} {a b : List Event}
    (entry : Entry p initial base) (first : Replay base (link initial) s a t)
    (returned : t.regs.get? .PC = some (link initial)) (second : Replay base (link initial) s b u) :
    b.length ≤ a.length ∧ (u.regs.get? .PC = some (link initial) → b = a ∧ u = t) := by
  have unique : (sites.map (·.offset)).Nodup := by decide +kernel
  have small {site : Site} (ok : site ∈ sites) : site.offset < 2^64 := by have := (geometry ok).2.2; omega
  have apart {site : Site} (ok : site ∈ sites) : base + BitVec.ofNat 64 site.offset ≠ target base :=
    fun eq => entry.codeApart _ (callee_base_inside entry) (eq ▸ site_within entry ok)
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨Nat.le_refl 0, fun _ => ⟨rfl, rfl⟩⟩
    | next _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | compare pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next site ok pc inside _ _ step _ ih =>
    cases second with
    | done => exact ⟨Nat.zero_le _, fun r => False.elim (inside (Option.some.inj (pc.symm.trans r)))⟩
    | compare childPC => exact False.elim (apart ok (Option.some.inj (pc.symm.trans childPC)))
    | next other otherOk otherPC _ _ _ otherEffect tail =>
      have eq := same_site unique ok otherOk (same_offset (small ok) (small otherOk) (Option.some.inj (pc.symm.trans otherPC)))
      subst other
      have state := EStateM.Result.ok.inj (step.symm.trans otherEffect)
      cases state.2
      obtain ⟨bound, finish⟩ := ih returned tail
      exact ⟨Nat.succ_le_succ bound, fun r => ⟨congrArg (_ :: ·) (finish r).1, (finish r).2⟩⟩
  | compare pc inside call resumed _ ih =>
    cases second with
    | done => exact ⟨Nat.zero_le _, fun r => False.elim (inside (Option.some.inj (pc.symm.trans r)))⟩
    | next site ok sitePC => exact False.elim (apart ok (Option.some.inj (sitePC.symm.trans pc)))
    | compare _ _ other otherResumed next =>
      obtain ⟨trace, same⟩ := child_unique entry pc call other resumed otherResumed
      cases same
      cases trace
      obtain ⟨bound, finish⟩ := ih returned next
      refine ⟨?_, fun r => ⟨congrArg (_ ++ ·) (finish r).1, (finish r).2⟩⟩
      simp only [List.length_append]
      omega

end Discv5.CandidateFind.RISCV64
