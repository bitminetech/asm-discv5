import Proofs.Discv5CandidateInsertRISCV64Deterministic
import Proofs.Discv5CandidateInsertRISCV64ReadOnly

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)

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

/-- Completed byte-equality executions from the same state have the same trace. -/
theorem equal_trace_unique {s t u : Machine} {base stop : Address}
    {a b : List Discv5.Model.ByteEqual.RISCV64.Observation}
    (outside : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
      stop ≠ base + BitVec.ofNat 64 site.offset)
    (first : Discv5.Model.ByteEqual.RISCV64.Replay base s a t)
    (second : Discv5.Model.ByteEqual.RISCV64.Replay base s b u)
    (lt : t.regs.get? .PC = some stop) (rt : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  have distinct : (Discv5.Model.ByteEqual.RISCV64.sites.map (·.offset)).Nodup := by decide +kernel
  have bounded {site : Discv5.LoadBE.RISCV64.Site} (h : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) : site.offset < 2^64 := by
    have limit := (Discv5.Model.ByteEqual.RISCV64.site_bounds h).1
    change site.offset + 4 ≤ 36 at limit
    omega
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site ok atPC => exact (outside site ok (Option.some.inj (lt.symm.trans atPC))).elim
  | next site ok here _ _ step _ ih =>
    cases second with
    | done => exact (outside site ok (Option.some.inj (rt.symm.trans here))).elim
    | next other otherOk otherPC _ _ otherStep next =>
      have eq := same_leaf_site distinct ok otherOk (same_leaf_offset (bounded ok) (bounded otherOk) (Option.some.inj (here.symm.trans otherPC)))
      subst other
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨traceEq, finalEq⟩ := ih next lt rt
      exact ⟨congrArg (_ :: ·) traceEq, finalEq⟩


/-- Completed closer executions from the same state have the same trace. -/
theorem closer_trace_unique {s t u : Machine} {base stop : Address}
    {a b : List Discv5.Model.Closer.RISCV64.Observation}
    (outside : ∀ site ∈ Discv5.Model.Closer.RISCV64.sites,
      stop ≠ base + BitVec.ofNat 64 site.offset)
    (first : Discv5.Model.Closer.RISCV64.Replay base s a t)
    (second : Discv5.Model.Closer.RISCV64.Replay base s b u)
    (lt : t.regs.get? .PC = some stop) (rt : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  have distinct : (Discv5.Model.Closer.RISCV64.sites.map (·.offset)).Nodup := by decide +kernel
  have bounded {site : Discv5.LoadBE.RISCV64.Site} (h : site ∈ Discv5.Model.Closer.RISCV64.sites) : site.offset < 2^64 := by
    have all : ∀ site ∈ Discv5.Model.Closer.RISCV64.sites, site.offset < 2^64 := by decide +kernel
    exact all site h
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site ok atPC => exact (outside site ok (Option.some.inj (lt.symm.trans atPC))).elim
  | next site ok here _ _ step _ ih =>
    cases second with
    | done => exact (outside site ok (Option.some.inj (rt.symm.trans here))).elim
    | next other otherOk otherPC _ _ otherStep next =>
      have eq := same_leaf_site distinct ok otherOk (same_leaf_offset (bounded ok) (bounded otherOk) (Option.some.inj (here.symm.trans otherPC)))
      subst other
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨traceEq, finalEq⟩ := ih next lt rt
      exact ⟨congrArg (_ :: ·) traceEq, finalEq⟩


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


/-- Find replay determinism, parameterized only by its code separation. -/
theorem find_trace_unique {s t u : Machine} {base stop : Address}
    {a b : List Discv5.CandidateFind.RISCV64.Event}
    (apart : ∀ site ∈ Discv5.CandidateFind.RISCV64.sites,
      base + BitVec.ofNat 64 site.offset ≠ Discv5.CandidateFind.RISCV64.target base)
    (childOutside : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
      Discv5.CandidateFind.RISCV64.resume base ≠
        Discv5.CandidateFind.RISCV64.target base + BitVec.ofNat 64 site.offset)
    (first : Discv5.CandidateFind.RISCV64.Replay base stop s a t)
    (returned : t.regs.get? .PC = some stop)
    (second : Discv5.CandidateFind.RISCV64.Replay base stop s b u)
    (otherReturned : u.regs.get? .PC = some stop) : a = b ∧ t = u := by
  have unique : (Discv5.CandidateFind.RISCV64.sites.map (·.offset)).Nodup := by decide +kernel
  have small {site : Discv5.LogDistance.RISCV64.Site}
      (ok : site ∈ Discv5.CandidateFind.RISCV64.sites) : site.offset < 2^64 := by
    have := (Discv5.CandidateFind.RISCV64.geometry ok).2.2
    omega
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | compare pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next site ok pc inside _ _ step _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | compare childPC => exact False.elim (apart site ok (Option.some.inj (pc.symm.trans childPC)))
    | next other otherOk otherPC _ _ _ otherEffect tail =>
      have eq := Discv5.CandidateFind.RISCV64.same_site unique ok otherOk
        (Discv5.CandidateFind.RISCV64.same_offset (small ok) (small otherOk) (Option.some.inj (pc.symm.trans otherPC)))
      subst other
      have state := EStateM.Result.ok.inj (step.symm.trans otherEffect)
      cases state.2
      obtain ⟨trace, final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ :: ·) trace, final⟩
  | compare pc inside call resumed _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | next site ok sitePC => exact False.elim (apart site ok (Option.some.inj (sitePC.symm.trans pc)))
    | compare _ _ other otherResumed next =>
      have one := call.1
      have two := other.1
      simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at one two
      obtain ⟨trace, same⟩ := equal_trace_unique childOutside one two resumed otherResumed
      cases same
      cases trace
      obtain ⟨trace, final⟩ := ih returned next otherReturned
      exact ⟨congrArg (_ ++ ·) trace, final⟩


/-- Lifting unique nested traces to the candidate-insert caller. -/
theorem replay_trace_unique_of_children {s t u : Machine} {base stop : Address}
    {a b : List Access}
    (children : ∀ (callee : Callee) (before after₁ after₂ : Machine)
      (trace₁ trace₂ : List Access) (offset : Nat),
      (offset, callee) ∈ calls →
      before.regs.get? .PC = some (childPC base callee) →
      ChildRun base callee before trace₁ after₁ →
      ChildRun base callee before trace₂ after₂ →
      after₁.regs.get? .PC = some (resumePC base offset) → after₂.regs.get? .PC = some (resumePC base offset) →
      trace₁ = trace₂ ∧ after₁ = after₂)
    (first : Replay base stop s a t) (returned : t.regs.get? .PC = some stop)
    (second : Replay base stop s b u) (otherReturned : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | child _ _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next i pc inside _ _ step _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | child callee _ _ childPC => exact False.elim (site_ne_child base i callee (Option.some.inj (pc.symm.trans childPC)))
    | next j otherPC _ _ _ otherStep tail =>
      have address := Option.some.inj (pc.symm.trans otherPC)
      have sites := site_at_same_address base i j address
      rw [← sites] at otherStep
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨trace, final⟩ := ih returned tail otherReturned
      simp only [sitePC, ← sites] at address ⊢
      exact ⟨congrArg (_ :: ·) trace, final⟩
  | child callee offset linked pc inside callerLink executed resumed _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | next i sitePC => exact False.elim (site_ne_child base i callee (Option.some.inj (sitePC.symm.trans pc)))
    | child other otherOffset otherLinked otherPC _ otherLink otherRun otherResumed tail =>
      have equalCallee := child_pc_injective base (Option.some.inj (pc.symm.trans otherPC))
      subst other
      have equalReturn := Option.some.inj (callerLink.symm.trans otherLink)
      rw [← equalReturn] at otherResumed
      obtain ⟨trace, same⟩ := children callee _ _ _ _ _ _ linked pc executed otherRun resumed otherResumed
      cases same
      cases trace
      obtain ⟨trace, final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ ++ ·) trace, final⟩


private theorem return_outside_child_site {p : Discv5.Bucket.RISCV64.Placement}
    {initial : Machine} {base : Address} (entry : Entry p initial base)
    {offset : Nat} {callee : Callee} (linked : (offset, callee) ∈ calls)
    {siteOffset : Nat} (fits : siteOffset < (childCode base callee).size) :
    resumePC base offset ≠ childPC base callee + BitVec.ofNat 64 siteOffset := by
  intro same
  have inside := offset_in_region (entry.textValid _ (child_code_listed base callee)) fits
  exact resume_outside_child entry linked (same ▸ inside)


private theorem child_trace_unique {p : Discv5.Bucket.RISCV64.Placement}
    {initial before after₁ after₂ : Machine} {base : Address} (entry : Entry p initial base)
    {callee : Callee} {trace₁ trace₂ : List Access} {offset : Nat}
    (linked : (offset, callee) ∈ calls)
    (pc : before.regs.get? .PC = some (childPC base callee))
    (left : ChildRun base callee before trace₁ after₁)
    (right : ChildRun base callee before trace₂ after₂)
    (leftRet : after₁.regs.get? .PC = some (resumePC base offset))
    (rightRet : after₂.regs.get? .PC = some (resumePC base offset)) :
    trace₁ = trace₂ ∧ after₁ = after₂ := by
  cases left with
  | equal one =>
    cases right with
    | equal two =>
      have a := one.1
      have b := two.1
      simp only [Discv5.Model.ByteEqual.RISCV64.pc, pc, Option.getD_some] at a b
      have outside : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
          resumePC base offset ≠ childPC base .equal + BitVec.ofNat 64 site.offset := by
        intro site member
        apply return_outside_child_site entry linked
        have h := (Discv5.Model.ByteEqual.RISCV64.site_bounds member).1
        change site.offset + 4 ≤ 36 at h
        change site.offset < 36
        omega
      obtain ⟨trace, state⟩ := equal_trace_unique outside a b leftRet rightRet
      exact ⟨congrArg (List.map equalAccess) trace, state⟩
  | closer one =>
    cases right with
    | closer two =>
      have a := one.1
      have b := two.1
      simp only [Discv5.Model.Closer.RISCV64.pc, pc, Option.getD_some] at a b
      have outside : ∀ site ∈ Discv5.Model.Closer.RISCV64.sites,
          resumePC base offset ≠ childPC base .closer + BitVec.ofNat 64 site.offset := by
        intro site member
        apply return_outside_child_site entry linked
        have h := (Discv5.Model.Closer.RISCV64.site_bounds member).1
        change site.offset + 4 ≤ 60 at h
        change site.offset < 60
        omega
      obtain ⟨trace, state⟩ := closer_trace_unique outside a b leftRet rightRet
      exact ⟨congrArg (List.map closerAccess) trace, state⟩
  | copy one =>
    cases right with
    | copy two =>
      have outside : ∀ site ∈ Discv5.Copy.RISCV64.sites,
          resumePC base offset ≠ childPC base .copy + BitVec.ofNat 64 site.offset := by
        intro site member
        apply return_outside_child_site entry linked
        change site.offset < 20
        have all : ∀ site ∈ Discv5.Copy.RISCV64.sites, site.offset < 20 := by decide +kernel
        exact all site member
      obtain ⟨trace, state⟩ := copy_trace_unique outside one.retires two.retires leftRet rightRet
      exact ⟨congrArg (List.map copyAccess) trace, state⟩
  | find one =>
    cases right with
    | find two =>
      have apart : ∀ site ∈ Discv5.CandidateFind.RISCV64.sites,
          childPC base .find + BitVec.ofNat 64 site.offset ≠
            Discv5.CandidateFind.RISCV64.target (childPC base .find) := by
        intro site member same
        have all : ∀ site ∈ Discv5.CandidateFind.RISCV64.sites,
            BitVec.ofNat 64 site.offset ≠ (-10048#64) := by decide +kernel
        apply all site member
        apply (BitVec.add_right_inj (childPC base .find)).mp
        simpa [Discv5.CandidateFind.RISCV64.target, BitVec.sub_eq_add_neg] using same
      have childOutside : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
          Discv5.CandidateFind.RISCV64.resume (childPC base .find) ≠
            Discv5.CandidateFind.RISCV64.target (childPC base .find) + BitVec.ofNat 64 site.offset := by
        intro site member same
        have all : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites,
            68#64 ≠ (-10048#64) + BitVec.ofNat 64 site.offset := by decide +kernel
        apply all site member
        apply (BitVec.add_right_inj (childPC base .find)).mp
        simpa [Discv5.CandidateFind.RISCV64.resume, Discv5.CandidateFind.RISCV64.target,
          BitVec.sub_eq_add_neg, BitVec.add_assoc] using same
      obtain ⟨trace, state⟩ := find_trace_unique apart childOutside one.1 one.2 two.1 two.2
      exact ⟨congrArg (List.map findAccess) trace, state⟩


/-- Complete caller executions have identical machine state and observations. -/
theorem replay_trace_unique {p : Discv5.Bucket.RISCV64.Placement}
    {initial s t u : Machine} {base stop : Address} {a b : List Access}
    (entry : Entry p initial base)
    (first : Replay base stop s a t) (returned : t.regs.get? .PC = some stop)
    (second : Replay base stop s b u) (otherReturned : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  apply replay_trace_unique_of_children (first := first) (second := second)
  · intro callee before after₁ after₂ trace₁ trace₂ offset linked pc left right leftRet rightRet
    exact child_trace_unique entry linked pc left right leftRet rightRet
  · exact returned
  · exact otherReturned


/-- Every caller replay prefix agrees with a completed caller replay. -/
theorem replay_trace_prefix {p : Discv5.Bucket.RISCV64.Placement}
    {initial s t u : Machine} {base stop : Address} {a b : List Access}
    (entry : Entry p initial base)
    (first : Replay base stop s a t) (returned : t.regs.get? .PC = some stop)
    (second : Replay base stop s b u) :
    ∃ suffix, a = b ++ suffix ∧ Replay base stop u suffix t := by
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | child _ _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next i pc inside fetched decoded step rest ih =>
    cases second with
    | done => exact ⟨_, by simp, .next i pc inside fetched decoded step rest⟩
    | child callee _ _ childPC => exact False.elim (site_ne_child base i callee (Option.some.inj (pc.symm.trans childPC)))
    | next j otherPC _ _ _ otherStep tail =>
      have address := Option.some.inj (pc.symm.trans otherPC)
      have sites := site_at_same_address base i j address
      rw [← sites] at otherStep
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨suffix, same, remaining⟩ := ih returned tail
      refine ⟨suffix, ?_, remaining⟩
      simp only [sitePC, ← sites, List.cons_append] at *
      exact congrArg (_ :: ·) same
  | child callee offset linked pc inside callerLink executed resumed rest ih =>
    cases second with
    | done => exact ⟨_, by simp, .child callee offset linked pc inside callerLink executed resumed rest⟩
    | next i sitePC => exact False.elim (site_ne_child base i callee (Option.some.inj (sitePC.symm.trans pc)))
    | child other otherOffset otherLinked otherPC _ otherLink otherRun otherResumed tail =>
      have equalCallee := child_pc_injective base (Option.some.inj (pc.symm.trans otherPC))
      subst other
      have equalReturn := Option.some.inj (callerLink.symm.trans otherLink)
      rw [← equalReturn] at otherResumed
      obtain ⟨trace, same⟩ := child_trace_unique entry linked pc executed otherRun resumed otherResumed
      cases same
      cases trace
      obtain ⟨suffix, same, remaining⟩ := ih returned tail
      refine ⟨suffix, ?_, remaining⟩
      simp only [List.append_assoc, same]

end Discv5.CandidateInsert.RISCV64
