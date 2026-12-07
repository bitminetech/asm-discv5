import Requirements.Discv5MsgFieldRISCV64
import Proofs.Discv5MsgFieldRISCV64Trace

namespace Discv5.Requirements.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.MsgField.RISCV64
open Discv5.Reference.MsgField
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 20000

private def expectedTrace (mapping : LinuxMapping) (s : Machine) (layout : Layout) : List Observation :=
  startTrace mapping s ++ loopTrace (pc s) (tableBase mapping s) 1 layout.childSpans (argument s).toNat

private theorem trace_bound {mapping : LinuxMapping} {s : Machine} {layout : Layout}
    (entry : Entry mapping s layout) : (expectedTrace mapping s layout).length ≤ bound := by
  have loop := loopTrace_bound (pc s) (tableBase mapping s) 1 (argument s).toNat layout.childSpans
  have widths := sum_positive entry.layoutValid.2
  have total := entry.layoutValid.1
  change 1 + layout.childSpans.sum ≤ capacity at total
  simp only [expectedTrace, List.length_append, startTrace, noReads, List.length_map,
    List.length_cons, List.length_nil]
  unfold bound
  omega

private theorem headerSpan {mapping : LinuxMapping} {s : Machine} {layout : Layout}
    (entry : Entry mapping s layout) : Span (headerExtent s) (header s + 8#64) 8 := by
  intro i inside
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  exact region_contains_offset _ entry.headerValid (8 + i) (by change 8 + i < 24; omega)

private theorem recordSpan {mapping : LinuxMapping} {s : Machine} {layout : Layout}
    (entry : Entry mapping s layout) (i : Nat) (inside : i < layout.records) :
    Span (recordExtent mapping s layout) (recordAddress (tableBase mapping s) i + 24#64) 8 := by
  intro j within
  simp only [recordAddress, BitVec.add_assoc]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply region_contains_offset _ entry.recordsValid
  change 32 * i + (24 + j) < 32 * layout.records
  omega

private theorem aligned_add (a b : Address) (left : a.toNat % 8 = 0) (right : b.toNat % 8 = 0) :
    (a+b).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, left, right]

private theorem recordAligned {mapping : LinuxMapping} {s : Machine} {layout : Layout}
    (entry : Entry mapping s layout) (i : Nat) :
    (recordAddress (tableBase mapping s) i + 24#64).toNat % 8 = 0 := by
  apply aligned_add _ _ _ (by decide)
  unfold recordAddress tableBase
  apply aligned_add _ _ (aligned_add _ _ entry.headerAligned entry.offsetAligned)
  change (BitVec.ofNat 64 (32 * i)).toNat % 8 = 0
  simp only [BitVec.toNat_ofNat]
  omega

private theorem canonical_replay {mapping : LinuxMapping} {s : Machine} {layout : Layout}
    (entry : Entry mapping s layout) :
    ∃ final, FramedReplay (pc s) s (expectedTrace mapping s layout) final ∧
      final.regs.get? .PC = some (link s) ∧
      final.regs.get? .x10 = some (referenceResult mapping s layout) := by
  have start : Cursor s (pc s) 0 s := by
    refine ⟨?_, Preserves.refl _⟩
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.atPC
  have rootGrant : authorizes (headerExtent s) (recordExtent mapping s layout)
      (tableBase mapping s + 24#64) 8 := by
    apply Or.inr
    simpa [recordAddress] using recordSpan entry 0 (by unfold Layout.records; omega)
  have rootAligned : (tableBase mapping s + 24#64).toNat % 8 = 0 := by
    simpa [recordAddress] using recordAligned entry 0
  obtain ⟨t, first, cursor, regs⟩ :=
    prologue entry.environment start entry.scratchRegister entry.indexRegister layout.records
      (.inl (headerSpan entry)) (aligned_add _ _ entry.headerAligned (by decide))
      rootGrant rootAligned entry.rootCount
  have grants (i : Nat) (inside : i < layout.records) :
      authorizes (headerExtent s) (recordExtent mapping s layout)
        (recordAddress (tableBase mapping s) i + 24#64) 8 ∧
      (recordAddress (tableBase mapping s) i + 24#64).toNat % 8 = 0 :=
    ⟨.inr (recordSpan entry i inside), recordAligned entry i⟩
  obtain ⟨final, traversed, returned, value⟩ :=
    walk entry.environment layout.childSpans 1 (argument s).toNat rfl entry.layoutValid.1
      (argument s).isLt entry.layoutValid.2 grants entry.childCounts cursor regs entry.returnRegister entry.returnAligned
  refine ⟨final, first.trans traversed, returned, ?_⟩
  rw [value, field_eq]
  rfl

private theorem encoding_eq {a b : Encoding} (same : fetchResult a = fetchResult b) : a = b := by
  cases a <;> cases b <;> simp [fetchResult] at same ⊢ <;> exact same

private theorem observations_match {base : Address} {s : Machine} {a b : Site}
    (ma : a ∈ sites) (mb : b ∈ sites)
    (address : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset)
    (encoding : a.encoding = b.encoding) (instructionEq : a.instr = b.instr) :
    observe base a s = observe base b s := by
  have scalar : a.scalar = b.scalar := by
    have leftShape := scalar_at ma
    have rightShape := scalar_at mb
    rw [encoding] at leftShape
    cases kind : b.encoding with
    | base =>
      rw [kind] at leftShape rightShape
      exact leftShape.symm.trans (instructionEq.trans rightShape)
    | compressed =>
      rw [kind] at leftShape rightShape
      rw [instructionEq, rightShape] at leftShape
      exact ExecutionResult.ExecuteAs.inj (Option.some.inj leftShape).symm
  simp only [observe, observationAt, address, encoding, scalar]

private theorem retire_matches {base : Address} {s leftAfter rightAfter : Machine} {a b : Site}
    (ma : a ∈ sites) (mb : b ∈ sites)
    (pcA : s.regs.get? .PC = some (base + BitVec.ofNat 64 a.offset))
    (pcB : s.regs.get? .PC = some (base + BitVec.ofNat 64 b.offset))
    (fetchA : (fetch ()).run s = .ok (fetchResult a.encoding) s)
    (fetchB : (fetch ()).run s = .ok (fetchResult b.encoding) s)
    (decodeA : a.encoding.decode.run s = .ok a.instr s)
    (decodeB : b.encoding.decode.run s = .ok b.instr s)
    (retireA : (retireDecoded a.encoding.width a.instr).run s = .ok true leftAfter)
    (retireB : (retireDecoded b.encoding.width b.instr).run s = .ok true rightAfter) :
    observe base a s = observe base b s ∧ leftAfter = rightAfter := by
  have enc := encoding_eq (EStateM.Result.ok.inj (fetchA.symm.trans fetchB)).1
  rw [enc] at decodeA
  have inst := (EStateM.Result.ok.inj (decodeA.symm.trans decodeB)).1
  rw [enc, inst] at retireA
  exact ⟨observations_match ma mb (Option.some.inj (pcA.symm.trans pcB)) enc inst,
    (EStateM.Result.ok.inj (retireA.symm.trans retireB)).2⟩

/-- Match arbitrary prefixes in the unfiltered Sail replay relation against the
constructed execution, including prefixes whose caller has not yet returned. -/
private theorem match_prefix {base returnAddress : Address} {s final other : Machine}
    {canonicalSites otherSites : List Observation}
    (outside : ∀ site ∈ sites, returnAddress ≠ base + BitVec.ofNat 64 site.offset)
    (run : FramedReplay base s canonicalSites final) (returns : final.regs.get? .PC = some returnAddress)
    (execution : Replay base s otherSites other) :
    otherSites.length ≤ canonicalSites.length ∧ Preserves s other ∧
      (other.regs.get? .PC = some returnAddress → canonicalSites = otherSites ∧ final = other) := by
  induction run generalizing other otherSites with
  | done s =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, Preserves.refl s, fun _ => ⟨rfl, rfl⟩⟩
    | next site member atPC =>
      exact False.elim (outside site member (Option.some.inj (returns.symm.trans atPC)))
  | @next s after final event tail first frame rest ih =>
    cases first with
    | next site member atPC fetched decoded retired unit =>
      cases unit
      cases execution with
      | done =>
        refine ⟨Nat.zero_le _, Preserves.refl s, fun returned => ?_⟩
        exact False.elim (outside site member (Option.some.inj (returned.symm.trans atPC)))
      | next alternative alternativeMember otherPC otherFetch otherDecode otherRetire otherRest =>
        obtain ⟨observation, state⟩ := retire_matches member alternativeMember atPC otherPC
          fetched otherFetch decoded otherDecode retired otherRetire
        obtain ⟨bound, protectedState, completed⟩ := ih returns (state.symm ▸ otherRest)
        refine ⟨Nat.succ_le_succ bound, frame.trans protectedState, fun returned => ?_⟩
        obtain ⟨sameTrace, sameFinal⟩ := completed returned
        exact ⟨by rw [observation, sameTrace], sameFinal⟩

private theorem prefix_info {mapping : LinuxMapping} {s reached : Machine} {layout : Layout} {trace : List Observation}
    (entry : Entry mapping s layout) (run : Replay (pc s) s trace reached) :
    trace.length ≤ bound ∧ Preserves s reached := by
  obtain ⟨_, expected, returned, _⟩ := canonical_replay entry
  obtain ⟨limited, frame, _⟩ := match_prefix entry.returnOutside expected returned run
  exact ⟨Nat.le_trans limited (trace_bound entry), frame⟩

private theorem post {mapping : LinuxMapping} {s final : Machine} {layout : Layout} {trace : List Observation}
    (entry : Entry mapping s layout) (run : Completed s final trace) :
    trace = expectedTrace mapping s layout ∧ final.regs.get? .x10 = some (referenceResult mapping s layout) ∧ Preserves s final := by
  obtain ⟨_, expected, returned, result⟩ := canonical_replay entry
  obtain ⟨_, frame, completed⟩ := match_prefix entry.returnOutside expected returned run.1
  obtain ⟨sameTrace, sameFinish⟩ := completed run.2
  exact ⟨sameTrace.symm, sameFinish ▸ result, frame⟩

private theorem permitted_read {mapping : LinuxMapping} {s : Machine} {layout : Layout}
    (entry : Entry mapping s layout) (read : Address × Nat)
    (found : read ∈ (expectedTrace mapping s layout).filterMap Observation.data) :
    read.2 = 8 ∧ authorizes (headerExtent s) (recordExtent mapping s layout) read.1 read.2 ∧
      ∀ i < read.2, mapping.readable (read.1 + BitVec.ofNat 64 i) := by
  simp only [expectedTrace, startTrace, List.filterMap_append, noReads_empty, List.nil_append,
    List.append_nil, List.filterMap_cons, observationAt, List.filterMap_nil,
    List.cons_append, List.mem_cons] at found
  have recordAllowed (i : Nat) (inside : i < layout.records) :
      authorizes (headerExtent s) (recordExtent mapping s layout)
        (recordAddress (tableBase mapping s) i + 24#64) 8 ∧
      ∀ j < 8, mapping.readable (recordAddress (tableBase mapping s) i + 24#64 + BitVec.ofNat 64 j) :=
    ⟨.inr (recordSpan entry i inside),
      fun j jIn => entry.environment.platform.readGrant _ (.inr (recordSpan entry i inside j jIn))⟩
  rcases found with offset | root | tail
  · subst read
    exact ⟨rfl, .inl (headerSpan entry),
      fun j jIn => entry.environment.platform.readGrant _ (.inl (headerSpan entry j jIn))⟩
  · subst read
    exact ⟨rfl, by simpa [recordAddress] using recordAllowed 0 (by unfold Layout.records; omega)⟩
  · obtain ⟨i, inside, rfl⟩ := loopTrace_reads (pc s) (tableBase mapping s) layout.childSpans 1
      (argument s).toNat layout.records rfl entry.layoutValid.2 read tail
    exact ⟨rfl, recordAllowed i inside⟩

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

private theorem permitted_fetch {mapping : LinuxMapping} {s final : Machine} {layout : Layout} {trace : List Observation}
    (entry : Entry mapping s layout) (run : Completed s final trace)
    (event : Observation) (found : event ∈ trace)
    (access : Address × Nat) (accessed : access ∈ event.fetches) :
    Span (codeExtent s) access.1 access.2 ∧
      ∀ i < access.2, mapping.executable (access.1 + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, fetches⟩ := fetch_site_of_trace run.1 found
  obtain ⟨wordBound, _, halfBound⟩ := site_bounds member
  have length : linkedBytes.length = executableExtent := rfl
  have contained : Span (codeExtent s) access.1 access.2 := by
    rw [fetches] at accessed
    unfold granulesAt at accessed
    split at accessed
    · rename_i aligned
      simp only [List.mem_singleton] at accessed
      subst access
      exact code_span (pc s) entry.environment.valid site.offset 4 (wordBound (relative_word_aligned (pc s) site.offset entry.environment.aligned aligned))
    · cases e : site.encoding
      · rw [e, List.mem_singleton] at accessed
        subst access
        exact code_span (pc s) entry.environment.valid site.offset 2 (by omega)
      · have baseBound := site_base_bound member e
        rw [e] at accessed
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
    {la lb : Layout} {x y : List Observation} (leftEntry : Entry mappingA a la)
    (rightEntry : Entry mappingB b lb) (same : PublicEq mappingA mappingB a b la lb)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, context, table, k, _, layout⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold expectedTrace startTrace
  rw [ip, context, table, k, layout]

private theorem reference_agrees {mapA mapB : LinuxMapping} {a b : Machine} {la lb : Layout}
    (same : PublicEq mapA mapB a b la lb) :
    referenceResult mapA a la = referenceResult mapB b lb := by
  obtain ⟨_, _, table, k, _, layout⟩ := same
  rw [referenceResult, referenceResult, table, k, layout]

theorem verified : Expected where
  reference mapping s children _ _ entry run := by
    rw [← ethlib_address_eq]
    exact (post entry run).2.1
  abi _ _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found => permitted_fetch entry run event found⟩
    rw [(post entry run).1]
    exact permitted_read entry
  termination _ _ _ entry := by
    obtain ⟨final, actual, returned, _⟩ := canonical_replay entry
    exact ⟨⟨final, _, ⟨actual.raw, returned⟩, trace_bound entry⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traces_agree aEntry bEntry same aRun bRun,
      ar.trans ((congrArg some (reference_agrees same)).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨traces_agree aEntry bEntry same.1 aRun bRun, af.memory, bf.memory,
      ar.trans ((congrArg some same.2).trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model) (traces_agree aEntry bEntry same aRun bRun)⟩
  effects _ _ _ _ _ entry run := by
    have saved := (prefix_info entry run).2
    exact ⟨saved.memory, saved.tags, saved.output⟩

end Discv5.Requirements.MsgField.RISCV64

namespace RISCV64.discv5_msg_field

theorem equal : Discv5.Requirements.MsgField.RISCV64.Expected :=
  Discv5.Requirements.MsgField.RISCV64.verified

end RISCV64.discv5_msg_field
