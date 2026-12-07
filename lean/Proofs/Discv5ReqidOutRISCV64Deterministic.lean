import Proofs.Discv5ReqidOutRISCV64Call
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 4096

private theorem same_offset {α : Type} {all : List α} (get : α → Nat)
    (single : (all.map get).Nodup) {a b : α} (aMem : a ∈ all) (bMem : b ∈ all)
    (same : get a = get b) : a = b := by
  have pair := List.pairwise_map.mp single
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

private theorem offsets_equal {base : Address} {m n : Nat} (mSmall : m < 2^64) (nSmall : n < 2^64)
    (eq : base + BitVec.ofNat 64 m = base + BitVec.ofNat 64 n) : m = n := by
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mSmall, Nat.mod_eq_of_lt nSmall] using h

private theorem caller_small {site : Site} (member : site ∈ sites) : site.offset < 2^64 := by
  have h := (geometry member).2.1
  change site.offset + 2 ≤ 82 at h
  omega

private theorem rlp_siteBound {site : RLPBytes.RISCV64.Site} (member : site ∈ RLPBytes.RISCV64.sites) :
    site.offset < 112 := by
  obtain ⟨n, fit, value⟩ := List.mem_iff_getElem.mp member
  have bound : ∀ i : Fin 36, (RLPBytes.RISCV64.siteAt i).offset < 112 := by decide +kernel
  exact value ▸ bound ⟨n, fit⟩

private theorem callee_small {site : RLPBytes.RISCV64.Site}
    (member : site ∈ RLPBytes.RISCV64.sites) : site.offset < 2^64 := by
  have h := rlp_siteBound member
  omega

private theorem caller_inside {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) {site : Site} (member : site ∈ sites) :
    (callerCode base).Contains (base + BitVec.ofNat 64 site.offset) := by
  have h := (geometry member).2.1
  change site.offset + 2 ≤ 82 at h
  exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.callerValid _ (by change site.offset < 84; omega)

private theorem callee_inside {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) {site : RLPBytes.RISCV64.Site}
    (member : site ∈ RLPBytes.RISCV64.sites) :
    (calleeCode base).Contains (target base + BitVec.ofNat 64 site.offset) := by
  exact Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.calleeValid _ (rlp_siteBound member)

theorem Replay.prefix {p : Placement} {initial s t u : Machine} {base : Address} {events head : List Access}
    (entry : Entry p initial base)
    (complete : Replay base (link initial) s events t) (returned : t.regs.get? .PC = some (link initial))
    (partialRun : Replay base (link initial) s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base (link initial) u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | caller _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans returned))).elim
    | callee _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans returned))).elim
  | caller site member pc inside fetched decoded retired rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .caller site member pc inside fetched decoded retired rest⟩
    | caller other otherMember otherPC _ _ _ otherRetired path =>
      have addr := Option.some.inj (pc.symm.trans otherPC)
      have eq := same_offset Site.offset (by decide +kernel : (sites.map Site.offset).Nodup)
        member otherMember (offsets_equal (caller_small member) (caller_small otherMember) addr)
      subst other
      cases retired.symm.trans otherRetired
      obtain ⟨tail, trace, suffix⟩ := ih returned path
      exact ⟨tail, congrArg (List.cons _) trace, suffix⟩
    | callee other otherMember otherPC _ _ _ _ _ =>
      have addr := Option.some.inj (pc.symm.trans otherPC)
      exact (entry.codeApart _ (callee_inside entry otherMember) (addr ▸ caller_inside entry member)).elim
  | callee site member pc inside fetched decoded retired rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .callee site member pc inside fetched decoded retired rest⟩
    | caller other otherMember otherPC _ _ _ _ _ =>
      have addr := Option.some.inj (pc.symm.trans otherPC)
      exact (entry.codeApart _ (callee_inside entry member) (addr.symm ▸ caller_inside entry otherMember)).elim
    | callee other otherMember otherPC _ _ _ otherRetired path =>
      have addr := Option.some.inj (pc.symm.trans otherPC)
      let offset := RLPBytes.RISCV64.Site.offset
      have single : (RLPBytes.RISCV64.sites.map offset).Nodup := by decide +kernel
      have eq := same_offset offset single member otherMember
        (offsets_equal (callee_small member) (callee_small otherMember) addr)
      subst other
      cases retired.symm.trans otherRetired
      obtain ⟨tail, trace, suffix⟩ := ih returned path
      exact ⟨tail, congrArg (List.cons _) trace, suffix⟩

theorem Replay.unique {p : Placement} {initial s t u : Machine} {base : Address} {events alternate : List Access}
    (entry : Entry p initial base) (a : Replay base (link initial) s events t) (b : Replay base (link initial) s alternate u)
    (left : t.regs.get? .PC = some (link initial)) (right : u.regs.get? .PC = some (link initial)) :
    t = u ∧ events = alternate := by
  obtain ⟨tail, trace, suffix⟩ := a.prefix entry left b
  cases suffix with
  | done => exact ⟨rfl, by simpa using trace⟩
  | caller _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans right))).elim
  | callee _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans right))).elim

end Discv5.ReqidOut.RISCV64
