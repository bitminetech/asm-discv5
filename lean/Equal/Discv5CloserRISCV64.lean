import Requirements.Discv5CloserRISCV64
import Proofs.Discv5CloserRISCV64Replay

namespace Discv5.Requirements.Closer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.Closer.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

private theorem canonical_replay {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    ∃ final, FramedReplay (pc s) s (callTrace (pc s) (left s) (right s) (target s) mapping) final ∧
      Preserves s final ∧ final.regs.get? .PC = some (link s) ∧
      final.regs.get? .x10 = some (referenceResult mapping s) := by
  have grants (i : Nat) (inside : i < 32) :
      authorized (leftExtent s) (rightExtent s) (targetExtent s) (left s + BitVec.ofNat 64 i) ∧
      authorized (leftExtent s) (rightExtent s) (targetExtent s) (right s + BitVec.ofNat 64 i) ∧
      authorized (leftExtent s) (rightExtent s) (targetExtent s) (target s + BitVec.ofNat 64 i) :=
    ⟨.inl (region_contains_offset (leftExtent s) entry.leftValid i inside),
      .inr (.inl (region_contains_offset (rightExtent s) entry.rightValid i inside)),
      .inr (.inr (region_contains_offset (targetExtent s) entry.targetValid i inside))⟩
  exact replay_call entry.environment entry.atPC (left s) (right s) (target s) (link s)
    entry.leftRegister entry.rightRegister entry.targetRegister entry.returnRegister entry.returnAligned grants

private theorem prefix_info {mapping : LinuxMapping} {s reached : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Replay (pc s) s trace reached) :
    trace.length ≤ 387 ∧ Preserves s reached := by
  obtain ⟨_, expected, _, returned, _⟩ := canonical_replay entry
  obtain ⟨bound, protectedState, _⟩ := expected.match_prefix entry.returnOutside returned run
  exact ⟨Nat.le_trans bound (callTrace_bound _ _ _ _ _), protectedState⟩

private theorem post {mapping : LinuxMapping} {s final : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Completed s final trace) :
    trace = callTrace (pc s) (left s) (right s) (target s) mapping ∧
      final.regs.get? .x10 = some (referenceResult mapping s) ∧ Preserves s final := by
  obtain ⟨_, expected, _, returned, result⟩ := canonical_replay entry
  obtain ⟨_, protectedState, completed⟩ := expected.match_prefix entry.returnOutside returned run.1
  obtain ⟨sameTrace, sameFinish⟩ := completed run.2
  exact ⟨sameTrace.symm, sameFinish ▸ result, protectedState⟩

private theorem permitted_read {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s)
    (address : Address)
    (found : address ∈ (callTrace (pc s) (left s) (right s) (target s) mapping).filterMap Observation.data) :
    authorized (leftExtent s) (rightExtent s) (targetExtent s) address ∧ mapping.readable address := by
  obtain ⟨i, inside, which | which | which⟩ := callTrace_reads _ _ _ _ _ _ found
  · subst address
    have allowed : authorized (leftExtent s) (rightExtent s) (targetExtent s) (left s + BitVec.ofNat 64 i) :=
      .inl (region_contains_offset (leftExtent s) entry.leftValid i inside)
    exact ⟨allowed, entry.environment.platform.readGrant _ allowed⟩
  · subst address
    have allowed : authorized (leftExtent s) (rightExtent s) (targetExtent s) (right s + BitVec.ofNat 64 i) :=
      .inr (.inl (region_contains_offset (rightExtent s) entry.rightValid i inside))
    exact ⟨allowed, entry.environment.platform.readGrant _ allowed⟩
  · subst address
    have allowed : authorized (leftExtent s) (rightExtent s) (targetExtent s) (target s + BitVec.ofNat 64 i) :=
      .inr (.inr (region_contains_offset (targetExtent s) entry.targetValid i inside))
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
  have bound := (site_bounds member).1
  have contained : Span (codeExtent s) access.1 access.2 := by
    rw [fetches] at accessed
    unfold granulesAt at accessed
    split at accessed
    · simp only [List.mem_singleton] at accessed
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
          exact code_span (pc s) entry.environment.valid (site.offset + 2) 2 (by omega)
  exact ⟨contained, fun i inside => entry.environment.platform.executeGrant _ (contained i inside)⟩

private theorem traces_agree {mappingA mappingB : LinuxMapping} {a b af bf : Machine}
    {x y : List Observation} (leftEntry : Entry mappingA a) (rightEntry : Entry mappingB b)
    (same : PublicEq mappingA mappingB a b) (first : Completed a af x) (second : Completed b bf y) :
    x = y := by
  obtain ⟨ip, l, r, t, _, publicWords⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold callTrace
  rw [← ip, ← l, ← r, ← t]
  apply congrArg (observationAt (pc a) (siteAt 0) none :: ·)
  apply loopTrace_congr
  intro i _ inside
  obtain ⟨leftEq, rightEq⟩ := publicWords i (by omega)
  rw [← l] at leftEq
  rw [← r] at rightEq
  exact ⟨leftEq, rightEq⟩

private theorem reference_agrees {mappingA mappingB : LinuxMapping} {a b : Machine}
    (same : LeaseAgreement mappingA mappingB a b) :
    referenceResult mappingA a = referenceResult mappingB b := by
  obtain ⟨⟨_, _, _, _, _, publicWords⟩, targetWords⟩ := same
  unfold referenceResult
  rw [Reference.Closer.compare_bytes, Reference.Closer.compare_bytes]
  apply Reference.Closer.scan_congr
  intro i _ inside
  exact ⟨(publicWords i (by omega)).1, (publicWords i (by omega)).2, targetWords i (by omega)⟩

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.1
  abi _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found access touched => permitted_fetch entry run event found access touched⟩
    rw [(post entry run).1]
    exact permitted_read entry
  termination _ _ entry := by
    obtain ⟨final, expected, _, returned, _⟩ := canonical_replay entry
    exact ⟨⟨final, _, ⟨expected.raw, returned⟩, callTrace_bound _ _ _ _ _⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ entryA entryB same runA runB := by
    obtain ⟨_, leftResult, leftFrame⟩ := post entryA runA
    obtain ⟨_, rightResult, rightFrame⟩ := post entryB runB
    exact ⟨leftFrame.memory, rightFrame.memory, leftResult.trans ((congrArg some (reference_agrees same)).trans rightResult.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ entryA entryB same runA runB := by
    obtain ⟨_, leftResult, leftFrame⟩ := post entryA runA
    obtain ⟨_, rightResult, rightFrame⟩ := post entryB runB
    exact ⟨traces_agree entryA entryB same.1 runA runB, leftFrame.memory, rightFrame.memory,
      leftResult.trans ((congrArg some same.2).trans rightResult.symm)⟩
  timing := by
    refine ⟨by decide +kernel, ?_⟩
    intro model _ _ _ _ _ _ _ _ leftEntry rightEntry samePublic leftRun rightRun
    exact congrArg (timingCost model) (traces_agree leftEntry rightEntry samePublic leftRun rightRun)
  effects _ _ _ _ entry run := by
    have frame := (prefix_info entry run).2
    exact ⟨frame.memory, frame.tags, frame.output⟩

end Discv5.Requirements.Closer.RISCV64

namespace RISCV64.discv5_closer

theorem equal : Discv5.Requirements.Closer.RISCV64.Expected :=
  Discv5.Requirements.Closer.RISCV64.verified

end RISCV64.discv5_closer
