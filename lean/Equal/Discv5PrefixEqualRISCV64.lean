import Requirements.Discv5PrefixEqualRISCV64
import Proofs.Discv5PrefixEqualRISCV64Replay

namespace Discv5.Requirements.PrefixEqual.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.PrefixEqual.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

private theorem canonical_replay {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    ∃ final, FramedReplay (pc s) s (callTrace (pc s) (left s) (right s) (bits s)) final ∧
      Preserves s final ∧ final.regs.get? .PC = some (link s) ∧
      final.regs.get? .x10 = some (referenceResult mapping s) := by
  have readable : readableTail (left s) (right s) (count s) (leftExtent s) (rightExtent s) := by
    intro i inside
    exact ⟨.inl (region_contains_offset (leftExtent s) entry.leftValid i inside),
      .inr (region_contains_offset (rightExtent s) entry.rightValid i inside)⟩
  exact replay_call entry.environment entry.atPC (left s) (right s) (remaining s) (link s)
    entry.leftRegister entry.rightRegister entry.countRegister entry.returnRegister entry.returnAligned readable

private theorem prefix_info {mapping : LinuxMapping} {s reached : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Replay (pc s) s trace reached) :
    trace.length ≤ retirementBudget s ∧ Preserves s reached := by
  obtain ⟨_, expected, _, returned, _⟩ := canonical_replay entry
  obtain ⟨bound, protectedState, _⟩ := expected.match_prefix entry.returnOutside returned run
  rw [callTrace_length] at bound
  exact ⟨bound, protectedState⟩

private theorem post {mapping : LinuxMapping} {s final : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Completed s final trace) :
    trace = callTrace (pc s) (left s) (right s) (bits s) ∧ trace.length = retirementBudget s ∧
      final.regs.get? .x10 = some (referenceResult mapping s) ∧ Preserves s final := by
  obtain ⟨_, expected, _, returned, result⟩ := canonical_replay entry
  obtain ⟨_, protectedState, completed⟩ := expected.match_prefix entry.returnOutside returned run.1
  obtain ⟨sameTrace, sameFinish⟩ := completed run.2
  exact ⟨sameTrace.symm, sameTrace ▸ callTrace_length _ _ _ _, sameFinish ▸ result, protectedState⟩

private theorem permitted_read {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s)
    (address : Address) (found : address ∈ (List.range (count s)).flatMap
      (fun i => [left s + BitVec.ofNat 64 i, right s + BitVec.ofNat 64 i])) :
    DataAuthorized s address ∧ mapping.readable address := by
  obtain ⟨i, inRange, which⟩ := List.mem_flatMap.mp found
  have inside := List.mem_range.mp inRange
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  have allowed : DataAuthorized s address := by
    rcases which with eq | eq
    · exact .inl (eq.symm ▸ region_contains_offset (leftExtent s) entry.leftValid i inside)
    · exact .inr (eq.symm ▸ region_contains_offset (rightExtent s) entry.rightValid i inside)
  exact ⟨allowed, entry.environment.platform.readGrant _ allowed⟩

private theorem fetch_site_of_trace {base : Address} {s final : Machine}
    {trace : List Observation} {event : Observation}
    (run : Replay base s trace final) (found : event ∈ trace) :
    ∃ site ∈ sites, event.fetches = granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding := by
  induction run with
  | done => simp at found
  | next site member _ _ _ _ _ ih =>
    rcases List.mem_cons.mp found with head | tail
    · exact ⟨site, member, by rw [head]; rfl⟩
    · exact ih tail

private theorem permitted_fetch {mapping : LinuxMapping} {s final : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Completed s final trace)
    (event : Observation) (found : event ∈ trace)
    (access : Address × Nat) (accessed : access ∈ event.fetches) :
    Span (codeExtent s) access.1 access.2 ∧
      ∀ i < access.2, mapping.executable (access.1 + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, fetches⟩ := fetch_site_of_trace run.1 found
  have lowBound : site.offset + 2 ≤ executableExtent := (site_bounds member).2
  have contained : Span (codeExtent s) access.1 access.2 := by
    rw [fetches] at accessed
    unfold granulesAt at accessed
    split at accessed
    next aligned =>
      have bound := site_word_bound entry.environment.aligned member aligned
      simp only [List.mem_singleton] at accessed
      subst access
      exact code_span (pc s) entry.environment.valid site.offset 4 bound
    · cases e : site.encoding
      · rw [e, List.mem_singleton] at accessed
        subst access
        exact code_span (pc s) entry.environment.valid site.offset 2 (by omega)
      · rw [e] at accessed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at accessed
        rcases accessed with low | high
        · subst access
          exact code_span (pc s) entry.environment.valid site.offset 2 (by omega)
        · subst access
          change Span (codeExtent s)
            (pc s + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
          rw [address_offset]
          exact code_span (pc s) entry.environment.valid (site.offset + 2) 2 (by have := site_base_bound member e; omega)
  exact ⟨contained, fun i inside => entry.environment.platform.executeGrant _ (contained i inside)⟩

private theorem traces_agree {mappingA mappingB : LinuxMapping} {a b af bf : Machine}
    {x y : List Observation} (leftEntry : Entry mappingA a) (rightEntry : Entry mappingB b)
    (samePublic : PublicEq a b) (runA : Completed a af x) (runB : Completed b bf y) : x = y := by
  obtain ⟨code, l, r, n, _⟩ := samePublic
  rw [(post leftEntry runA).1, (post rightEntry runB).1, code, l, r, n]

private theorem reference_agrees {mappingA mappingB : LinuxMapping} {a b : Machine}
    (entry : Entry mappingA a) (agreement : LeaseAgreement mappingA mappingB a b) :
    referenceResult mappingA a = referenceResult mappingB b := by
  obtain ⟨⟨_, leftEq, rightEq, bitsEq, _⟩, memory⟩ := agreement
  have leftBytes (i : Nat) (inside : i < count a) :
      mappingA.byteAt (left a + BitVec.ofNat 64 i) = mappingB.byteAt (left a + BitVec.ofNat 64 i) :=
    memory _ (.inl (region_contains_offset (leftExtent a) entry.leftValid i inside))
  have rightBytes (i : Nat) (inside : i < count a) :
      mappingA.byteAt (right a + BitVec.ofNat 64 i) = mappingB.byteAt (right a + BitVec.ofNat 64 i) :=
    memory _ (.inr (region_contains_offset (rightExtent a) entry.rightValid i inside))
  have comparisons :
      ((List.range (bits a / 8)).all (fun i =>
        mappingA.byteAt (left a + BitVec.ofNat 64 i) == mappingA.byteAt (right a + BitVec.ofNat 64 i))) =
      ((List.range (bits a / 8)).all (fun i =>
        mappingB.byteAt (left a + BitVec.ofNat 64 i) == mappingB.byteAt (right a + BitVec.ofNat 64 i))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    have extent (i : Nat) (inside : i < bits a / 8) : i < count a := by
      simp only [count, Reference.prefixBytes]
      omega
    constructor
    · intro h i inside
      rw [← leftBytes i (extent i inside), ← rightBytes i (extent i inside)]
      exact h i inside
    · intro h i inside
      rw [leftBytes i (extent i inside), rightBytes i (extent i inside)]
      exact h i inside
  unfold referenceResult Reference.prefixEqual Reference.byteEqual
  rw [← leftEq, ← rightEq, ← bitsEq, comparisons]
  by_cases whole : bits a % 8 = 0
  · simp [whole]
  · have inside : bits a / 8 < count a := by simp [count, Reference.prefixBytes, whole]
    simp only [leftBytes _ inside, rightBytes _ inside]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.2.1
  abi _ _ _ _ entry run := ⟨run.2, (post entry run).2.2.2⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, ?_, fun event found access touched => permitted_fetch entry run event found access touched⟩
    · rw [(post entry run).1]
      exact callTrace_reads _ _ _ _
    · intro address found
      rw [(post entry run).1, callTrace_reads] at found
      exact permitted_read entry address found
  termination _ _ entry := by
    obtain ⟨final, expected, _, returned, _⟩ := canonical_replay entry
    exact ⟨⟨final, _, ⟨expected.raw, returned⟩, callTrace_length _ _ _ _⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ leftEntry rightEntry agreement leftRun rightRun := by
    obtain ⟨_, _, leftResult, leftFrame⟩ := post leftEntry leftRun
    obtain ⟨_, _, rightResult, rightFrame⟩ := post rightEntry rightRun
    exact ⟨leftFrame.memory, rightFrame.memory,
      leftResult.trans ((congrArg some (reference_agrees leftEntry agreement)).trans rightResult.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ leftEntry rightEntry disclosed leftRun rightRun := by
    obtain ⟨_, _, leftResult, leftFrame⟩ := post leftEntry leftRun
    obtain ⟨_, _, rightResult, rightFrame⟩ := post rightEntry rightRun
    exact ⟨traces_agree leftEntry rightEntry disclosed.1 leftRun rightRun,
      leftResult.trans ((congrArg some disclosed.2).trans rightResult.symm), leftFrame.memory, rightFrame.memory⟩
  timing := by
    refine ⟨by decide +kernel, ?_⟩
    intro model _ _ _ _ _ _ _ _ leftEntry rightEntry samePublic leftRun rightRun
    exact congrArg (timingCost model) (traces_agree leftEntry rightEntry samePublic leftRun rightRun)
  effects _ _ _ _ entry run := by
    have frame := (prefix_info entry run).2
    exact ⟨frame.memory, frame.tags, frame.output⟩

end Discv5.Requirements.PrefixEqual.RISCV64

namespace RISCV64.discv5_prefix_equal

theorem equal : Discv5.Requirements.PrefixEqual.RISCV64.Expected :=
  Discv5.Requirements.PrefixEqual.RISCV64.verified

end RISCV64.discv5_prefix_equal
