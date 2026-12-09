import Proofs.Discv5IPFitsRISCV64Function

set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)

private theorem ordered_offsets : (sites.map Site.offset).Pairwise (· < ·) := by decide +kernel

theorem site_for {s : Site} (h : s ∈ sites) : ∃ i : Index, siteAt i = s := by
  obtain ⟨i, fits, eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, fits⟩, eq⟩

private theorem slot_eq {i j : Index} (eq : (siteAt i).offset = (siteAt j).offset) : i = j := by
  have grow (a b : Index) (ordered : a.val < b.val) : (siteAt a).offset < (siteAt b).offset := by
    have mono := List.pairwise_iff_getElem.mp ordered_offsets a.val b.val
      (show a.val < (sites.map Site.offset).length from a.isLt)
      (show b.val < (sites.map Site.offset).length from b.isLt) ordered
    simpa only [List.getElem_map, siteAt] using mono
  apply Fin.ext
  by_cases equal : i.val = j.val
  · exact equal
  · rcases Nat.lt_or_gt_of_ne equal with lt | gt
    · exact ((Nat.ne_of_lt (grow i j lt)) eq).elim
    · exact ((Nat.ne_of_lt (grow j i gt)) eq.symm).elim

theorem same_site {base : Address} {a b : Site}
    (left : a ∈ sites) (right : b ∈ sites)
    (atPC : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  obtain ⟨i, rfl⟩ := site_for left
  obtain ⟨j, rfl⟩ := site_for right
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp atPC)
  have li : (siteAt i).offset < 2 ^ 64 := by have h := (geometry (site_mem i)).2.2; omega
  have lj : (siteAt j).offset < 2 ^ 64 := by have h := (geometry (site_mem j)).2.2; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt li, Nat.mod_eq_of_lt lj] at offset
  exact congrArg siteAt (slot_eq offset)

theorem BodyReplay.prefix {base stop : Address} {s t u : Machine} {complete head : List Discv5.Bucket.RISCV64.Access}
    (all : BodyReplay base stop s complete t) (returned : t.regs.get? .PC = some stop)
    (someSteps : BodyReplay base stop s head u) :
    ∃ tail, complete = head ++ tail ∧ BodyReplay base stop u tail t := by
  induction all generalizing u head with
  | done =>
    cases someSteps with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans returned))).elim
  | next i member atPC running fetched decoded retired rest ih =>
    cases someSteps with
    | done => exact ⟨_, rfl, .next i member atPC running fetched decoded retired rest⟩
    | next j member' atPC' _ _ _ retired' rest' =>
      cases same_site member member' (Option.some.inj (atPC.symm.trans atPC'))
      cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩


theorem caller_ne_lan {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) {site : Site} (member : site ∈ sites) :
    base + BitVec.ofNat 64 site.offset ≠ lanTarget base := by
  intro eq
  have bound := (geometry member).2.2
  have valid := entry.callerValid
  change base.toNat + 320 ≤ 2^64 at valid
  have left : (base + BitVec.ofNat 64 site.offset).toNat = base.toNat + site.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.offset < 2^64), Nat.mod_eq_of_lt (by omega)]
  have right : (lanTarget base).toNat = base.toNat - 240 := BitVec.toNat_sub_of_le entry.codeBelow
  have h := congrArg BitVec.toNat eq
  rw [left, right] at h
  have low := entry.codeBelow
  omega

theorem caller_ne_prefix {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) {site : Site} (member : site ∈ sites) :
    base + BitVec.ofNat 64 site.offset ≠ prefixTarget base := by
  intro eq
  have bound := (geometry member).2.2
  have valid := entry.callerValid
  change base.toNat + 320 ≤ 2^64 at valid
  have low := entry.codeBelow
  have left : (base + BitVec.ofNat 64 site.offset).toNat = base.toNat + site.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.offset < 2^64), Nat.mod_eq_of_lt (by omega)]
  have right : (prefixTarget base).toNat = base.toNat - 64 := BitVec.toNat_sub_of_le (by change 64 ≤ base.toNat; omega)
  have h := congrArg BitVec.toNat eq
  rw [left, right] at h
  omega

theorem lan_ne_prefix {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : lanTarget base ≠ prefixTarget base := by
  intro eq
  have low := entry.codeBelow
  have left : (lanTarget base).toNat = base.toNat - 240 := BitVec.toNat_sub_of_le low
  have right : (prefixTarget base).toNat = base.toNat - 64 := BitVec.toNat_sub_of_le (by change 64 ≤ base.toNat; omega)
  have h := congrArg BitVec.toNat eq
  rw [left, right] at h
  omega

theorem caller_outside_prefix {p : Discv5.Bucket.RISCV64.Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) {site : Site} (member : site ∈ sites) :
    ∀ child ∈ Discv5.Model.PrefixEqual.RISCV64.sites,
      base + BitVec.ofNat 64 site.offset ≠ prefixTarget base + BitVec.ofNat 64 child.offset := by
  intro child childMem eq
  have callerBound := (geometry member).2.2
  have childBound := (Discv5.Model.PrefixEqual.RISCV64.site_bounds childMem).2
  change child.offset + 2 ≤ 60 at childBound
  have valid := entry.callerValid
  change base.toNat + 320 ≤ 2^64 at valid
  have low := entry.codeBelow
  have pre : (prefixTarget base).toNat = base.toNat - 64 :=
    BitVec.toNat_sub_of_le (by change 64 ≤ base.toNat; omega)
  have leftNat : (base + BitVec.ofNat 64 site.offset).toNat = base.toNat + site.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.offset < 2^64), Nat.mod_eq_of_lt (by omega)]
  have rightNat : (prefixTarget base + BitVec.ofNat 64 child.offset).toNat = base.toNat - 64 + child.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : child.offset < 2^64), pre, Nat.mod_eq_of_lt (by omega)]
  have same := congrArg BitVec.toNat eq
  rw [leftNat, rightNat] at same
  omega

end Discv5.IPFits.RISCV64

namespace Discv5.IPFits.RISCV64.PrefixDeterminism
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.Model.PrefixEqual.RISCV64

private theorem ordered_offsets : (Discv5.Model.PrefixEqual.RISCV64.sites.map Site.offset).Pairwise (· < ·) := by decide +kernel
private theorem site_bounds : ∀ i : Fin 20, (Discv5.Model.PrefixEqual.RISCV64.siteAt i).offset < 2^64 := by decide +kernel
private theorem site_for {s : Site} (h : s ∈ Discv5.Model.PrefixEqual.RISCV64.sites) : ∃ i : Fin 20, Discv5.Model.PrefixEqual.RISCV64.siteAt i = s := by
  obtain ⟨i, fits, eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, fits⟩, eq⟩
private theorem slot_eq {i j : Fin 20} (eq : (Discv5.Model.PrefixEqual.RISCV64.siteAt i).offset = (Discv5.Model.PrefixEqual.RISCV64.siteAt j).offset) : i = j := by
  have grow (a b : Fin 20) (ordered : a.val < b.val) : (Discv5.Model.PrefixEqual.RISCV64.siteAt a).offset < (Discv5.Model.PrefixEqual.RISCV64.siteAt b).offset := by
    have mono := List.pairwise_iff_getElem.mp ordered_offsets a.val b.val
      (show a.val < (Discv5.Model.PrefixEqual.RISCV64.sites.map Site.offset).length from a.isLt)
      (show b.val < (Discv5.Model.PrefixEqual.RISCV64.sites.map Site.offset).length from b.isLt) ordered
    simpa only [List.getElem_map, Discv5.Model.PrefixEqual.RISCV64.siteAt] using mono
  apply Fin.ext
  by_cases equal : i.val = j.val
  · exact equal
  · rcases Nat.lt_or_gt_of_ne equal with lt | gt
    · exact ((Nat.ne_of_lt (grow i j lt)) eq).elim
    · exact ((Nat.ne_of_lt (grow j i gt)) eq.symm).elim
private theorem same_site {base : Address} {a b : Site}
    (left : a ∈ Discv5.Model.PrefixEqual.RISCV64.sites) (right : b ∈ Discv5.Model.PrefixEqual.RISCV64.sites)
    (atPC : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  obtain ⟨i, rfl⟩ := site_for left
  obtain ⟨j, rfl⟩ := site_for right
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp atPC)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (site_bounds i), Nat.mod_eq_of_lt (site_bounds j)] at offset
  exact congrArg Discv5.Model.PrefixEqual.RISCV64.siteAt (slot_eq offset)

theorem match_prefix {base stop : Address} {s t u : Machine} {complete head : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (outside : ∀ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites, stop ≠ base + BitVec.ofNat 64 site.offset)
    (all : Discv5.Model.PrefixEqual.RISCV64.Replay base s complete t) (returned : t.regs.get? .PC = some stop)
    (someSteps : Discv5.Model.PrefixEqual.RISCV64.Replay base s head u) :
    ∃ tail, complete = head ++ tail ∧ Discv5.Model.PrefixEqual.RISCV64.Replay base u tail t := by
  induction all generalizing u head with
  | done =>
    cases someSteps with
    | done => exact ⟨[], rfl, .done _⟩
    | next site member pc _ _ _ _ => exact (outside site member (Option.some.inj (returned.symm.trans pc))).elim
  | next i member atPC fetched decoded retired rest ih =>
    cases someSteps with
    | done => exact ⟨_, rfl, .next i member atPC fetched decoded retired rest⟩
    | next j member' atPC' _ _ retired' rest' =>
      cases same_site member member' (Option.some.inj (atPC.symm.trans atPC'))
      cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩

theorem unique {base stop : Address} {s t u : Machine} {left right : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (outside : ∀ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites, stop ≠ base + BitVec.ofNat 64 site.offset)
    (a : Discv5.Model.PrefixEqual.RISCV64.Replay base s left t) (b : Discv5.Model.PrefixEqual.RISCV64.Replay base s right u)
    (ta : t.regs.get? .PC = some stop) (tb : u.regs.get? .PC = some stop) :
    t = u ∧ left = right := by
  obtain ⟨tail, order, suffix⟩ := match_prefix outside a ta b
  cases suffix with
  | done => exact ⟨rfl, by simpa using order⟩
  | next site member pc _ _ _ _ => exact (outside site member (Option.some.inj (tb.symm.trans pc))).elim

end Discv5.IPFits.RISCV64.PrefixDeterminism
