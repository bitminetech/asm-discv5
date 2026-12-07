import Proofs.Discv5RequestMessageRISCV64Replay
import Proofs.Discv5RequestMessageRISCV64Prologue
import Proofs.Discv5MsgFinishRISCV64Deterministic

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private inductive LinkedSite where
  | caller (site : Site) (inside : site ∈ sites)
  | finish (site : Site) (inside : site ∈ MsgFinish.RISCV64.sites)
  | header (site : RLPHeader.RISCV64.Site) (inside : site ∈ RLPHeader.RISCV64.sites)
  | copy (site : LoadBE.RISCV64.Site) (inside : site ∈ Copy.RISCV64.sites)
  | store (site : LoadBE.RISCV64.Site) (inside : site ∈ StoreBE.RISCV64.sites)
  | scalar (site : RLPUInt.RISCV64.Site) (inside : site ∈ RLPUInt.RISCV64.sites)

private def LinkedSite.region (base : Address) : LinkedSite → Region
  | .caller .. => callerCode base
  | .finish .. => finishCode base
  | .header .. => headerCode base
  | .copy .. => copyCode base
  | .store .. => storeCode base
  | .scalar .. => uintCode base

private def LinkedSite.offset : LinkedSite → Nat
  | .caller s _ | .finish s _ => s.offset
  | .header s _ => s.offset
  | .copy s _ | .store s _ => s.offset
  | .scalar s _ => s.offset

private def LinkedSite.pc (s : LinkedSite) (base : Address) : Address :=
  (s.region base).base + BitVec.ofNat 64 s.offset

private def LinkedSite.retire : LinkedSite → SailM Bool
  | .caller s _ => retireDecoded s.encoding.width s.instr
  | .finish s _ => MsgFinish.RISCV64.retireDecoded s.encoding.width s.instr
  | .header s _ => RLPHeader.RISCV64.retireDecoded s.encoding.width s.instr
  | .copy s _ => Copy.RISCV64.retireDecoded s.encoding.width s.instr
  | .store s _ => StoreBE.RISCV64.retireDecoded s.encoding.width s.instr
  | .scalar s _ => RLPUInt.RISCV64.retireDecoded s.encoding.width s.instr

private def LinkedSite.observe (s : Machine) (base : Address) (pick : LinkedSite) : Access :=
  match pick with
  | .caller site _ => observed s (pick.pc base) site
  | .finish site _ => MsgFinish.RISCV64.observed s (pick.pc base) site
  | .header site _ => MsgFinish.RISCV64.headerAccess
      (RLPHeader.RISCV64.observe (pick.pc base) site (RLPHeader.RISCV64.pointer s) (RLPHeader.RISCV64.storeValue s site))
  | .copy site _ => MsgFinish.RISCV64.copyAccess
      (Copy.RISCV64.observe (pick.pc base) site (Copy.RISCV64.pointer s) (Copy.RISCV64.sourcePointer s))
  | .store site _ => storeAccess (StoreBE.RISCV64.observe (pick.pc base) site (StoreBE.RISCV64.pointer s))
  | .scalar site _ => uintAccess
      (RLPUInt.RISCV64.observe (pick.pc base) site (RLPUInt.RISCV64.pointer s) (RLPUInt.RISCV64.storeValue s site))

private theorem by_index {α : Type} {xs : List α} {elem : α} {f : α → Nat} {max : Nat}
    (member : elem ∈ xs) (tight : ∀ i : Fin xs.length, f xs[i.val] < max) : f elem < max := by
  obtain ⟨idx, fit, eq⟩ := List.mem_iff_getElem.mp member
  exact eq ▸ tight ⟨idx, fit⟩

private theorem LinkedSite.bound (site : LinkedSite) (base : Address) :
    site.offset < (site.region base).size := by
  cases site with
  | caller s mem =>
    have h := (geometry mem).2.1
    change s.offset + 2 ≤ 182 at h
    change s.offset < 184
    omega
  | finish s mem =>
    have h := (MsgFinish.RISCV64.geometry mem).2.1
    change s.offset + 2 ≤ 152 at h
    change s.offset < 152
    omega
  | header _ mem => exact MsgFinish.RISCV64.header_site_bound mem
  | copy _ mem => exact Copy.RISCV64.siteBound mem
  | store s mem =>
    change s.offset < 24
    exact by_index (f := LoadBE.RISCV64.Site.offset) mem (by decide +kernel)
  | scalar s mem =>
    change s.offset < 76
    exact by_index (f := RLPUInt.RISCV64.Site.offset) mem (by decide +kernel)

private theorem LinkedSite.sites_mem (site : LinkedSite) (base : Address) : site.region base ∈ code base := by
  cases site <;> simp [LinkedSite.region, code]

private theorem LinkedSite.small (site : LinkedSite) : site.offset < 2^64 := by
  have sized := site.bound 0#64
  cases site <;> change _ < (2:Nat)^64 <;> change _ < _ at sized <;>
    simp only [LinkedSite.region, callerCode, finishCode, MsgFinish.RISCV64.callerCode, headerCode,
      MsgFinish.RISCV64.headerCode, RLPHeader.RISCV64.textRegion, copyCode, MsgFinish.RISCV64.copyCode,
      Copy.RISCV64.codeRegion, storeCode, StoreBE.RISCV64.codeRegion, uintCode, RLPUInt.RISCV64.textRegion] at sized <;> omega

private theorem LinkedSite.contains {p : Discv5.Bucket.RISCV64.Placement} {init : Machine} {base : Address}
    (entry : Entry p init base) (site : LinkedSite) : (site.region base).Contains (site.pc base) := by
  have valid := entry.codeValid _ (site.sites_mem base)
  have bound := site.bound base
  have span := regionSpan valid (offset := site.offset) (width := 1) (by omega) 0 (by decide)
  simpa only [LinkedSite.pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span

private theorem same_offset {α : Type} (offset : α → Nat) {xs : List α} (unique : (xs.map offset).Nodup)
    {a b : α} (aMem : a ∈ xs) (bMem : b ∈ xs) (equal : offset a = offset b) : a = b := by
  have pair := List.pairwise_map.mp unique
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp aMem
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp bMem
  have distinct := List.pairwise_iff_getElem.mp pair
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have different := distinct i j hi hj lt
    rw [atI, atJ] at different
    exact (different equal).elim
  · subst j
    exact atI.symm.trans atJ
  · have different := distinct j i hj hi gt
    rw [atI, atJ] at different
    exact (different equal.symm).elim

private theorem opposite_of_pairwise {a b : Region} {xs : List Region} :
    xs.Pairwise Region.Disjoint → a ∈ xs → b ∈ xs → a ≠ b → a.Disjoint b := by
  intro pair left right diff
  induction xs with
  | nil => contradiction
  | cons h tail ih =>
    have ⟨disjoint, rest⟩ := List.pairwise_cons.mp pair
    have leftSplit := List.mem_cons.mp left
    have rightSplit := List.mem_cons.mp right
    rcases leftSplit with eqA | tailA <;> rcases rightSplit with eqB | tailB
    · exact (diff (eqA.trans eqB.symm)).elim
    · subst h
      exact disjoint b tailB
    · subst h
      exact fun x ia ib => disjoint a tailA x ib ia
    · exact ih rest tailA tailB

private theorem LinkedSite.at_pc {p : Discv5.Bucket.RISCV64.Placement} {init : Machine} {base : Address}
    (entry : Entry p init base) (a b : LinkedSite) (equal : a.pc base = b.pc base) :
    a = b := by
  have regionEq : a.region base = b.region base := by
    by_cases same : a.region base = b.region base
    · exact same
    · have apart := opposite_of_pairwise entry.codeApart (a.sites_mem base) (b.sites_mem base) same
      exact (apart _ (a.contains entry) (equal.symm ▸ b.contains entry)).elim
  have equalOffsets : a.offset = b.offset := by
    have sa := a.small
    have sb := b.small
    unfold LinkedSite.pc at equal
    rw [regionEq] at equal
    have eq := congrArg BitVec.toNat ((BitVec.add_right_inj (b.region base).base).mp equal)
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sa, Nat.mod_eq_of_lt sb] using eq
  have paired := entry.codeApart
  -- Regions are disjoint and every region contains the established concrete PC.
  -- The list order is independent of their placement in the address space.
  have variants : (code base).Nodup := by
    have inhabited : ∀ r ∈ code base, r.Contains r.base := by
      intro r member
      have size : 0 < r.size := by
        simp only [code, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (show 0 < 184 by decide)
        · exact (show 0 < 24 by decide)
        · exact (show 0 < 76 by decide)
        · exact (show 0 < 152 by decide)
        · exact (show 0 < 68 by decide)
        · exact (show 0 < 20 by decide)
      exact ⟨Nat.le_refl _, by omega⟩
    change (code base).Pairwise (· ≠ ·)
    rw [List.pairwise_iff_getElem] at paired ⊢
    intro i j hi hj lt eq
    have hit := inhabited ((code base)[i]) (List.getElem_mem hi)
    exact paired i j hi hj lt _ hit (eq ▸ hit)
  let ordinal : LinkedSite → Fin 6
    | .caller .. => 0
    | .finish .. => 3
    | .header .. => 4
    | .copy .. => 5
    | .store .. => 1
    | .scalar .. => 2
  have atIndex (t : LinkedSite) : (code base)[(ordinal t).val]'(by exact (ordinal t).isLt) = t.region base := by
    cases t <;> rfl
  have sameKind : ordinal a = ordinal b := by
    apply Fin.ext
    have distinct := List.pairwise_iff_getElem.mp variants
    rcases Nat.lt_trichotomy (ordinal a).val (ordinal b).val with lt | eq | gt
    · exact (distinct _ _ (ordinal a).isLt (ordinal b).isLt lt ((atIndex a).trans (regionEq.trans (atIndex b).symm))).elim
    · exact eq
    · exact (distinct _ _ (ordinal b).isLt (ordinal a).isLt gt ((atIndex b).trans (regionEq.symm.trans (atIndex a).symm))).elim
  cases a <;> cases b
  all_goals try
    have mismatch := congrArg Fin.val sameKind
    dsimp only [ordinal] at mismatch
    omega
  all_goals
    congr 1
    first
    | exact same_offset Site.offset (xs := sites) (by decide +kernel) ‹_ ∈ sites› ‹_ ∈ sites› equalOffsets
    | exact same_offset Site.offset (xs := MsgFinish.RISCV64.sites) (by decide +kernel)
        ‹_ ∈ MsgFinish.RISCV64.sites› ‹_ ∈ MsgFinish.RISCV64.sites› equalOffsets
    | exact same_offset RLPHeader.RISCV64.Site.offset (xs := RLPHeader.RISCV64.sites) (by decide +kernel)
        ‹_ ∈ RLPHeader.RISCV64.sites› ‹_ ∈ RLPHeader.RISCV64.sites› equalOffsets
    | exact same_offset LoadBE.RISCV64.Site.offset (xs := Copy.RISCV64.sites) (by decide +kernel)
        ‹_ ∈ Copy.RISCV64.sites› ‹_ ∈ Copy.RISCV64.sites› equalOffsets
    | exact same_offset LoadBE.RISCV64.Site.offset (xs := StoreBE.RISCV64.sites) (by decide +kernel)
        ‹_ ∈ StoreBE.RISCV64.sites› ‹_ ∈ StoreBE.RISCV64.sites› equalOffsets
    | exact same_offset RLPUInt.RISCV64.Site.offset (xs := RLPUInt.RISCV64.sites) (by decide +kernel)
        ‹_ ∈ RLPUInt.RISCV64.sites› ‹_ ∈ RLPUInt.RISCV64.sites› equalOffsets

private structure StepRecord (base : Address) (s t : Machine) (event : Access) where
  site : LinkedSite
  pc : s.regs.get? .PC = some (site.pc base)
  retired : site.retire.run s = .ok true t
  observed : event = site.observe s base

private theorem StepRecord.unique {p : Discv5.Bucket.RISCV64.Placement} {init s t u : Machine}
    {base : Address} {one two : Access} (entry : Entry p init base)
    (a : StepRecord base s t one) (b : StepRecord base s u two) : t = u ∧ one = two := by
  have eq := a.site.at_pc entry b.site (Option.some.inj (a.pc.symm.trans b.pc))
  have retired := a.retired.symm.trans (eq.symm ▸ b.retired)
  cases retired
  exact ⟨rfl, a.observed.trans ((congrArg (fun i => i.observe s base) eq).trans b.observed.symm)⟩

private theorem replay_view {base stop : Address} {s t : Machine} {trace : List Access}
    (run : Replay base stop s trace t) :
    (trace = [] ∧ t = s) ∨
    ∃ u first tail, trace = first :: tail ∧ first.pc ≠ stop ∧ Nonempty (StepRecord base s u first) ∧ Replay base stop u tail t := by
  cases run with
  | done => exact .inl ⟨rfl, rfl⟩
  | caller site member pc inside _ _ retired rest =>
    exact .inr ⟨_, _, _, rfl, inside, ⟨⟨.caller site member, pc, retired, rfl⟩⟩, rest⟩
  | finish site member pc inside _ _ retired rest =>
    exact .inr ⟨_, _, _, rfl, inside, ⟨⟨.finish site member, pc, retired, rfl⟩⟩, rest⟩
  | header site member pc inside _ _ retired rest =>
    exact .inr ⟨_, _, _, rfl, inside, ⟨⟨.header site member, pc, retired, rfl⟩⟩, rest⟩
  | copy site member pc inside _ _ retired rest =>
    exact .inr ⟨_, _, _, rfl, inside, ⟨⟨.copy site member, pc, retired, rfl⟩⟩, rest⟩
  | store site member pc inside _ _ retired rest =>
    exact .inr ⟨_, _, _, rfl, inside, ⟨⟨.store site member, pc, retired, rfl⟩⟩, rest⟩
  | uint site member pc inside _ _ retired rest =>
    exact .inr ⟨_, _, _, rfl, inside, ⟨⟨.scalar site member, pc, retired, rfl⟩⟩, rest⟩

private theorem LinkedSite.event_pc (a : LinkedSite) (base : Address) (s : Machine) :
    (a.observe s base).pc = a.pc base := by
  cases a <;> rfl

theorem Replay.prefix {p : Discv5.Bucket.RISCV64.Placement} {init s t u : Machine}
    {base : Address} {events head : List Access} (entry : Entry p init base)
    (complete : Replay base (link init) s events t) (returned : t.regs.get? .PC = some (link init))
    (partialRun : Replay base (link init) s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base (link init) u tail t := by
  induction events generalizing s u head with
  | nil =>
    rcases replay_view complete with ⟨_, rfl⟩ | ⟨_, _, _, no, _, _, _⟩
    · rcases replay_view partialRun with ⟨rfl, rfl⟩ | ⟨_, a, _, _, inside, ⟨st⟩, _⟩
      · exact ⟨[], rfl, .done _⟩
      · rw [st.observed, st.site.event_pc] at inside
        exact (inside (Option.some.inj (st.pc.symm.trans returned))).elim
    · contradiction
  | cons first events ih =>
    obtain ⟨mid, event, es, fixed, _, ⟨left⟩, next⟩ :=
      (replay_view complete).resolve_left (by rintro ⟨h, _⟩; contradiction)
    obtain ⟨rfl, rfl⟩ := List.cons.inj fixed
    rcases replay_view partialRun with ⟨rfl, rfl⟩ | ⟨mid2, h, hs, rfl, _, ⟨right⟩, next2⟩
    · exact ⟨_, rfl, complete⟩
    · obtain ⟨rfl, rfl⟩ := left.unique entry right
      obtain ⟨rest, agree, suffix⟩ := ih next next2
      exact ⟨rest, congrArg (List.cons _) agree, suffix⟩

theorem Replay.end_unique {p : Discv5.Bucket.RISCV64.Placement} {init s t u : Machine}
    {base : Address} {left right : List Access} (entry : Entry p init base)
    (a : Replay base (link init) s left t) (ar : t.regs.get? .PC = some (link init))
    (b : Replay base (link init) s right u) (br : u.regs.get? .PC = some (link init)) :
    t = u ∧ left = right := by
  obtain ⟨suffix, trace, rest⟩ := a.prefix entry ar b
  rcases replay_view rest with ⟨rfl, rfl⟩ | ⟨m, first, tail, _, inside, ⟨step⟩, _⟩
  · exact ⟨rfl, trace.trans (List.append_nil _)⟩
  · rw [step.observed, step.site.event_pc] at inside
    exact (inside (Option.some.inj (step.pc.symm.trans br))).elim

theorem Replay.prefix_bound {p : Discv5.Bucket.RISCV64.Placement} {init s t u : Machine}
    {base : Address} {trace head : List Access} (entry : Entry p init base)
    (complete : Replay base (link init) s trace t) (returned : t.regs.get? .PC = some (link init))
    (partialRun : Replay base (link init) s head u) : head.length ≤ trace.length := by
  obtain ⟨_, rfl, _⟩ := complete.prefix entry returned partialRun
  rw [List.length_append]
  omega

end Discv5.RequestMessage.RISCV64
