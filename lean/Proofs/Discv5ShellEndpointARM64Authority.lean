import Proofs.Discv5ShellEndpointARM64Run

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation Span slice)

set_option maxRecDepth 7500
set_option maxHeartbeats 5000000

private theorem fetch_grant {profile : Profile} {s : State} (entry : Entry profile s)
    (site : Nat) (bound : site < 34) :
    Span s.pc 136 (sitePC s.pc site) 4 ∧ s.mem.canExec (sitePC s.pc site) 4 = true :=
  ⟨slice (off := 4 * site) (by omega), (entry.imageLoaded ⟨site, bound⟩).2.1⟩

private theorem grant_plain {profile : Profile} {s : State} (entry : Entry profile s)
    (site : Nat) (bound : site < 34) : Granted s (plain s site) := by
  obtain ⟨fetch, exec⟩ := fetch_grant entry site bound
  refine ⟨fetch, exec, ?_, ?_⟩ <;> intro _ _ h <;> contradiction

private theorem grant_reading {profile : Profile} {s : State} (entry : Entry profile s)
    (site off width : Nat) (bound : site < 34) (fit : off + width ≤ 24) :
    Granted s (reading s site off width) := by
  obtain ⟨fetch, exec⟩ := fetch_grant entry site bound
  refine ⟨fetch, exec, ?_, ?_⟩
  · intro a n h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨slice fit, (read_slice entry (Discv5.ENREndpoint.ARM64.Frame.refl _ _) off width fit).1⟩
  · intro _ _ h
    contradiction

private theorem grant_writing {profile : Profile} {s : State} (entry : Entry profile s)
    (site off width : Nat) (bound : site < 34) (fit : off + width ≤ 32) :
    Granted s (writing s site off width) := by
  obtain ⟨fetch, exec⟩ := fetch_grant entry site bound
  refine ⟨fetch, exec, ?_, ?_⟩
  · intro _ _ h
    contradiction
  · intro a n h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨slice fit, write_slice entry (Discv5.ENREndpoint.ARM64.Frame.refl _ _) off width fit⟩

set_option linter.unusedSimpArgs false in
theorem grant_trace {profile : Profile} {s : State} (entry : Entry profile s) :
    ∀ e ∈ nativeTrace profile s, Granted s e := by
  intro event member
  unfold nativeTrace prepareTrace at member
  by_cases mac : profile = .macos <;>
    first | rw [if_pos mac] at member | rw [if_neg mac] at member
  all_goals
    by_cases four : is4 profile s <;> try simp only [four, if_true, if_false] at member
  all_goals try
    have _ : ¬ is4 profile s := four
    by_cases six : is6 profile s <;> try simp only [six, if_true, if_false] at member
  all_goals try
    have _ : is6 profile s := six
    unfold mapTrace at member
    cases pref : lowPrefix s <;> cases marker : mappedTag s <;>
      simp only [pref, marker, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_true, if_false] at member
  all_goals
    simp only [tail0, tail4, tail6, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    repeat' first | rcases member with member | member
  all_goals
    try subst event
    first
    | apply grant_plain entry <;> decide
    | apply grant_reading entry <;> decide
    | apply grant_writing entry <;> decide

private theorem ipv6_tag (profile : Profile) : (inet6 profile).zeroExtend 16 ≠ 2#16 := by
  cases profile <;> decide

private theorem family4_iff (profile : Profile) (s : State) : is4 profile s ↔ familyTag profile s = 2#16 := by
  unfold is4 familyTag
  by_cases h : family profile s = 2#16
  · simp [h]
  · by_cases six : family profile s = (inet6 profile).zeroExtend 16 <;> simp [h, six] <;> decide

private theorem family6_iff (profile : Profile) (s : State) : is6 profile s ↔ familyTag profile s = 10#16 := by
  unfold is6 familyTag
  by_cases h : family profile s = 2#16
  · rw [if_pos h]
    exact iff_of_false (fun eq => ipv6_tag profile (eq.symm.trans h)) (by decide)
  · rw [if_neg h]
    by_cases six : family profile s = (inet6 profile).zeroExtend 16
    · rw [if_pos six]
      exact iff_of_true six rfl
    · rw [if_neg six]
      exact iff_of_false six (by decide)

theorem trace_public {profile : Profile} {s u : State} (pub : SamePublic profile s u) :
    nativeTrace profile s = nativeTrace profile u := by
  have h4 : is4 profile s = is4 profile u := propext (by rw [family4_iff, family4_iff, pub.tag])
  have h6 : is6 profile s = is6 profile u := propext (by rw [family6_iff, family6_iff, pub.tag])
  by_cases four : is4 profile u
  · have left : is4 profile s := h4.mpr four
    simp only [nativeTrace, if_pos left, if_pos four, prepareTrace, plain, reading, writing, tail4,
      sitePC, pub.code, pub.source, pub.target]
  · have left : ¬ is4 profile s := fun h => four (h4.mp h)
    by_cases six : is6 profile u
    · have left6 : is6 profile s := h6.mpr six
      have tag6 := (family6_iff _ _).mp left6
      have prefixSame := pub.prefixEq tag6
      have mappedSame : (lowPrefix s && mappedTag s) = (lowPrefix u && mappedTag u) := by
        by_cases pref : lowPrefix s = true
        · rw [pub.marker tag6 pref, prefixSame]
        · have absent : lowPrefix s = false := Bool.eq_false_iff.mpr pref
          rw [← prefixSame, absent]
          rfl
      simp only [nativeTrace, if_neg left, if_neg four, if_pos left6, if_pos six, prepareTrace,
        mapTrace, plain, reading, writing, tail4, tail6, sitePC, pub.code, pub.source, pub.target]
      rw [mappedSame, prefixSame]
    · have left6 : ¬ is6 profile s := fun h => six (h6.mp h)
      simp only [nativeTrace, if_neg left, if_neg four, if_neg left6, if_neg six, prepareTrace,
        plain, reading, writing, tail0, sitePC, pub.code, pub.source, pub.target]

set_option linter.unusedSimpArgs false in
theorem trace_bound (profile : Profile) (s : State) : (nativeTrace profile s).length ≤ 26 := by
  have prepareLength : (prepareTrace profile s).length = 6 := rfl
  unfold nativeTrace
  by_cases four : is4 profile s
  · simp only [if_pos four, List.length_append, prepareLength, tail4, List.length_cons, List.length_nil]
    decide
  · by_cases six : is6 profile s
    · simp only [if_neg four, if_pos six, List.length_append, prepareLength, mapTrace]
      cases pref : lowPrefix s <;> cases marker : mappedTag s <;>
        simp only [pref, marker, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_true, if_false,
          tail4, tail6, List.length_append, List.length_cons, List.length_nil] <;> decide
    · simp only [if_neg four, if_neg six, List.length_append, prepareLength, tail0, List.length_cons, List.length_nil]
      decide

set_option linter.unusedSimpArgs false in
private theorem read_reg_write_other (s : State) (w r : BitVec 5) (v : Address) (different : r ≠ w) :
    (s.writeReg64 (.gpr w) v).regs.read r = s.regs.read r := by
  by_cases ignored : (w == 31#5) = true <;>
    simp only [State.writeReg64, ignored, Bool.false_eq_true, if_true, if_false, RegFile.read, RegFile.write, different]

macro "shell_endpoint_state" : tactic => `(tactic|
  simp (disch := assumption) only [returned4, returned6, returned0, marked4, marked6, tagged4, tagged6, wrote4, wrote6, loaded6,
    ready4, readyMapped, afterMapped, afterPrefix, afterOr, afterMarker, afterLow, afterWide, afterFamily6,
    afterFamily4, prepared, portStored, portReversed, portLoaded, cleared, clearedPart, compare32, writeAt,
    memoryAt, State.setPC, State.setMem, State.setPState, read_reg_write_other])

set_option linter.unusedSimpArgs false in

theorem native_abi {profile : Profile} {s : State} (entry : Entry profile s) :
    Preserved s (nativeState profile s) := by
  unfold nativeState
  split
  · refine ⟨entry.running, rfl, rfl, ?_⟩
    intro r h0 h9 h10 h11 h12 h13
    shell_endpoint_state
  · split
    · split
      · refine ⟨entry.running, rfl, rfl, ?_⟩
        intro r h0 h9 h10 h11 h12 h13
        shell_endpoint_state
      · unfold ready6
        split <;> refine ⟨entry.running, rfl, rfl, ?_⟩ <;>
          intro r h0 h9 h10 h11 h12 h13 <;> shell_endpoint_state
    · refine ⟨entry.running, rfl, rfl, ?_⟩
      intro r h0 h9 h10 h11 h12 h13
      shell_endpoint_state

theorem native_effects (profile : Profile) (s : State) : EnvironmentalFrame s (nativeState profile s) := by
  unfold nativeState EnvironmentalFrame
  split
  · rfl
  · split
    · split
      · rfl
      · unfold ready6
        split <;> rfl
    · rfl

end Discv5.ShellEndpoint.ARM64
