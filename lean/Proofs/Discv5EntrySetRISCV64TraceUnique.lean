import Proofs.Discv5EntrySetRISCV64Bound

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem same_leaf_site {ss : List Discv5.LoadBE.RISCV64.Site}
    (distinct : (ss.map (·.offset)).Nodup) {a b : Discv5.LoadBE.RISCV64.Site}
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

private theorem same_leaf_offset {base : Address} {a b : Discv5.LoadBE.RISCV64.Site}
    (aSmall : a.offset < 2^64) (bSmall : b.offset < 2^64)
    (same : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a.offset = b.offset := by
  have value := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aSmall, Nat.mod_eq_of_lt bSmall] using value

/-- Completed copy executions from the same state have the same trace. -/
theorem copy_trace_unique {s t u : Machine} {base stop : Address}
    {a b : List Discv5.Copy.RISCV64.Access}
    (outside : ∀ site ∈ Discv5.Copy.RISCV64.sites,
      stop ≠ base + BitVec.ofNat 64 site.offset)
    (first : Discv5.Copy.RISCV64.Retires base s a t)
    (second : Discv5.Copy.RISCV64.Retires base s b u)
    (lt : t.regs.get? .PC = some stop) (rt : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  have distinct : (Discv5.Copy.RISCV64.sites.map (·.offset)).Nodup := by decide +kernel
  have bounded {site : Discv5.LoadBE.RISCV64.Site} (h : site ∈ Discv5.Copy.RISCV64.sites) : site.offset < 2^64 := by
    have all : ∀ site ∈ Discv5.Copy.RISCV64.sites, site.offset < 2^64 := by decide +kernel
    exact all site h
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site ok atPC => exact (outside site ok (Option.some.inj (lt.symm.trans atPC))).elim
  | next site ok here _ _ step _ _ ih =>
    cases second with
    | done => exact (outside site ok (Option.some.inj (rt.symm.trans here))).elim
    | next other otherOk otherPC _ _ otherStep _ next =>
      have eq := same_leaf_site distinct ok otherOk (same_leaf_offset (bounded ok) (bounded otherOk) (Option.some.inj (here.symm.trans otherPC)))
      subst other
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨traceEq, finalEq⟩ := ih next lt rt
      exact ⟨congrArg (_ :: ·) traceEq, finalEq⟩


private theorem site_same (base : Address) (i j : SiteIndex)
    (same : sitePC base i = sitePC base j) : i = j := by
  have offsets := (BitVec.add_right_inj base).mp same
  have distinct : ∀ i j : SiteIndex, BitVec.ofNat 64 (siteAt i).offset =
      BitVec.ofNat 64 (siteAt j).offset → i = j := by decide +kernel
  exact distinct i j offsets

private theorem site_copy_apart (base : Address) (i : SiteIndex) : sitePC base i ≠ copyPC base := by
  intro same
  have eq := (BitVec.add_right_inj base).mp (by simpa [sitePC,copyPC,BitVec.sub_eq_add_neg] using same)
  have impossible : ∀ i : SiteIndex, BitVec.ofNat 64 (siteAt i).offset ≠ (-4464#64) := by decide +kernel
  exact impossible i eq

private theorem copy_trace_unique_for_entry {p : Placement} {initial before after₁ after₂ : Machine}
    {base : Address} (entry : Entry p initial base) {a b : List Discv5.Copy.RISCV64.Access}
    {offset : Nat} (linked : offset ∈ callOffsets)
    (left : Discv5.Copy.RISCV64.Call (copyPC base) before after₁ a)
    (right : Discv5.Copy.RISCV64.Call (copyPC base) before after₂ b)
    (leftRet : after₁.regs.get? .PC = some (resumePC base offset))
    (rightRet : after₂.regs.get? .PC = some (resumePC base offset)) : a = b ∧ after₁ = after₂ := by
  have outside : ∀ site ∈ Discv5.Copy.RISCV64.sites,
      resumePC base offset ≠ copyPC base + BitVec.ofNat 64 site.offset := by
    intro site member equal
    apply resume_away entry linked
    rw [equal]
    apply offset_in_region (entry.textValid (copyCode base) (by simp [text]))
    exact Discv5.Copy.RISCV64.siteBound member
  exact copy_trace_unique outside left.retires right.retires leftRet rightRet


theorem replay_trace_unique {p : Placement} {initial s t u : Machine} {base stop : Address}
    {a b : List Access} (entry : Entry p initial base)
    (first : Replay base stop s a t) (returned : t.regs.get? .PC = some stop)
    (second : Replay base stop s b u) (otherReturned : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | copy _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next i pc inside _ _ step _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | copy _ _ childPC => exact False.elim (site_copy_apart base i (Option.some.inj (pc.symm.trans childPC)))
    | next j otherPC _ _ _ otherStep tail =>
      have same := site_same base i j (Option.some.inj (pc.symm.trans otherPC))
      subst j
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨trace,final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ :: ·) trace,final⟩
  | copy offset linked pc inside callerLink executed resumed _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | next i sitePC => exact False.elim (site_copy_apart base i (Option.some.inj (sitePC.symm.trans pc)))
    | copy otherOffset otherLinked otherPC _ otherLink otherRun otherResumed tail =>
      have equalReturn := Option.some.inj (callerLink.symm.trans otherLink)
      rw [← equalReturn] at otherResumed
      obtain ⟨trace,same⟩ := copy_trace_unique_for_entry entry linked executed otherRun resumed otherResumed
      cases same
      cases trace
      obtain ⟨trace,final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ ++ ·) trace,final⟩

theorem replay_trace_prefix {p : Placement} {initial s t u : Machine} {base stop : Address}
    {a b : List Access} (entry : Entry p initial base)
    (first : Replay base stop s a t) (returned : t.regs.get? .PC = some stop)
    (second : Replay base stop s b u) :
    ∃ suffix, a = b ++ suffix ∧ Replay base stop u suffix t := by
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨[],rfl,.done _⟩
    | next _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | copy _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next i pc inside fetched decoded step rest ih =>
    cases second with
    | done => exact ⟨_,by simp,.next i pc inside fetched decoded step rest⟩
    | copy _ _ childPC => exact False.elim (site_copy_apart base i (Option.some.inj (pc.symm.trans childPC)))
    | next j otherPC _ _ _ otherStep tail =>
      have same := site_same base i j (Option.some.inj (pc.symm.trans otherPC))
      subst j
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨suffix,eq,remaining⟩ := ih returned tail
      exact ⟨suffix,congrArg (_ :: ·) eq,remaining⟩
  | copy offset linked pc inside callerLink executed resumed rest ih =>
    cases second with
    | done => exact ⟨_,by simp,.copy offset linked pc inside callerLink executed resumed rest⟩
    | next i sitePC => exact False.elim (site_copy_apart base i (Option.some.inj (sitePC.symm.trans pc)))
    | copy otherOffset otherLinked otherPC _ otherLink otherRun otherResumed tail =>
      have equalReturn := Option.some.inj (callerLink.symm.trans otherLink)
      rw [← equalReturn] at otherResumed
      obtain ⟨trace,same⟩ := copy_trace_unique_for_entry entry linked executed otherRun resumed otherResumed
      cases same
      cases trace
      obtain ⟨suffix,eq,remaining⟩ := ih returned tail
      exact ⟨suffix,by simp only [List.append_assoc,eq],remaining⟩

end Discv5.EntrySet.RISCV64
