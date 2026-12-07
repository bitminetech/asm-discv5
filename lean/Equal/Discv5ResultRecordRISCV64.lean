import Requirements.Discv5ResultRecordRISCV64
import Proofs.Discv5ResultRecordRISCV64Run

namespace Discv5.Requirements.ResultRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.ResultRecord.RISCV64
open Discv5.Reference.ResultRecord
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 20000

private theorem trace_bound (mapping : LinuxMapping) (s : Machine) :
    (callTrace mapping s).length ≤ bound := by
  unfold callTrace
  split <;> simp [bound]

private theorem offset_span (region : Region) (valid : region.Valid) (offset width : Nat)
    (bound : offset + width ≤ region.size) :
    Span region (region.base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_contains_offset region valid _ (by omega)

private theorem aligned_add (a b : Address) (left : a.toNat % 8 = 0) (right : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, left, right]

private theorem contextSpan {mapping : LinuxMapping} {s : Machine}
    (entry : Entry mapping s) (localRecord : selected s = 0#64) :
    Span (contextExtent s) (scratch s + 8#64) 8 :=
  offset_span (contextExtent s) (entry.contextValid localRecord) 8 8 (by simp [contextExtent, localRecord])

private theorem localSpan {mapping : LinuxMapping} {s : Machine}
    (entry : Entry mapping s) (localRecord : selected s = 0#64) :
    Span (recordExtent mapping s) (stateBase mapping s + 184#64) 8 := by
  have val := entry.recordValid
  rw [recordExtent, if_pos localRecord] at val ⊢
  exact offset_span _ val 184 8 (by change 192 ≤ 492; decide)

private theorem slotSpan {mapping : LinuxMapping} {s : Machine}
    (entry : Entry mapping s) (slotRecord : selected s ≠ 0#64) :
    Span (recordExtent mapping s) (selected s + 136#64) 8 := by
  have val := entry.recordValid
  rw [recordExtent, if_neg slotRecord] at val ⊢
  exact offset_span _ val 136 8 (by change 144 ≤ 448; decide)

private theorem canonical_replay {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    ∃ final, FramedReplay (pc s) s (callTrace mapping s) final ∧
      final.regs.get? .PC = some (link s) ∧ returnPair final = expectedPair mapping s := by
  have start : Cursor s (pc s) 0 s := by
    refine ⟨?_, Preserves.refl _⟩
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.atPC
  obtain ⟨final, run, returned, resultWord, resultLen⟩ :=
    call_run entry.environment start entry.scratchRegister entry.selectorRegister entry.returnRegister
      entry.returnAligned
      (fun zero => ⟨.inl (contextSpan entry zero), aligned_add _ _ (entry.contextAligned zero) (by decide),
        .inr (localSpan entry zero), aligned_add _ _ (entry.stateAligned zero) (by decide)⟩)
      (fun nonzero => ⟨.inr (slotSpan entry nonzero), aligned_add _ _ (entry.slotAligned nonzero) (by decide)⟩)
  refine ⟨final, run, returned, ?_⟩
  unfold returnPair expectedPair
  rw [resultWord, resultLen]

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

private theorem prefix_info {mapping : LinuxMapping} {s reached : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Replay (pc s) s trace reached) :
    trace.length ≤ bound ∧ Preserves s reached := by
  obtain ⟨_, expected, returned, _⟩ := canonical_replay entry
  obtain ⟨limited, frame, _⟩ := match_prefix entry.returnOutside expected returned run
  exact ⟨Nat.le_trans limited (trace_bound mapping s), frame⟩

private theorem post {mapping : LinuxMapping} {s final : Machine} {trace : List Observation}
    (entry : Entry mapping s) (run : Completed s final trace) :
    trace = callTrace mapping s ∧ returnPair final = expectedPair mapping s ∧ Preserves s final := by
  obtain ⟨_, expected, returned, result⟩ := canonical_replay entry
  obtain ⟨_, frame, completed⟩ := match_prefix entry.returnOutside expected returned run.1
  obtain ⟨sameTrace, sameFinish⟩ := completed run.2
  exact ⟨sameTrace.symm, sameFinish ▸ result, frame⟩

private theorem permitted_read {mapping : LinuxMapping} {s : Machine}
    (entry : Entry mapping s) (read : Address × Nat)
    (found : read ∈ (callTrace mapping s).filterMap Observation.data) : ReadAllowed mapping s read := by
  by_cases localRecord : selected s = 0#64
  · have observed : read = (scratch s + 8#64, 8) ∨ read = (stateBase mapping s + 184#64, 8) := by
      simpa [callTrace, localRecord, List.filterMap_cons, observationAt] using found
    rcases observed with rfl | rfl
    · exact ⟨rfl, .inl (contextSpan entry localRecord),
        fun i inside => entry.environment.platform.readGrant _ (.inl (contextSpan entry localRecord i inside))⟩
    · exact ⟨rfl, .inr (localSpan entry localRecord),
        fun i inside => entry.environment.platform.readGrant _ (.inr (localSpan entry localRecord i inside))⟩
  · have observed : read = (selected s + 136#64, 8) := by
      simpa [callTrace, localRecord, List.filterMap_cons, observationAt] using found
    subst read
    exact ⟨rfl, .inr (slotSpan entry localRecord),
      fun i inside => entry.environment.platform.readGrant _ (.inr (slotSpan entry localRecord i inside))⟩

private theorem result_borrow {mapping : LinuxMapping} {s : Machine}
    (entry : Entry mapping s) : ResultBorrow mapping s := by
  unfold ResultBorrow
  dsimp only
  have bounded := entry.recordValid
  by_cases localRecord : selected s = 0#64
  · have fits := entry.localLength localRecord
    have value : outcome mapping s = (stateBase mapping s + 192#64,
        mappedBytes mapping (stateBase mapping s + 184#64) 8) := by
      simp [outcome, access, localRecord, stateBase, statePointerOffset, localLengthOffset, localRecordOffset]
    rw [value]
    have span : Span (recordExtent mapping s) (stateBase mapping s + 192#64)
        (mappedBytes mapping (stateBase mapping s + 184#64) 8).toNat := by
      rw [recordExtent, if_pos localRecord] at bounded ⊢
      intro i inside
      exact offset_span _ bounded 192 capacity (by change 492 ≤ 492; decide)
        i (Nat.lt_of_lt_of_le inside fits)
    exact ⟨fits, span, fun i inside => entry.environment.platform.readGrant _ (.inr (span i inside))⟩
  · have fits := entry.slotLength localRecord
    have value : outcome mapping s = (selected s + 144#64, mappedBytes mapping (selected s + 136#64) 8) := by
      simp [outcome, access, localRecord, slotLengthOffset, slotRecordOffset]
    rw [value]
    have span : Span (recordExtent mapping s) (selected s + 144#64)
        (mappedBytes mapping (selected s + 136#64) 8).toNat := by
      rw [recordExtent, if_neg localRecord] at bounded ⊢
      intro i inside
      exact offset_span _ bounded 144 capacity (by change 444 ≤ 448; decide)
        i (Nat.lt_of_lt_of_le inside fits)
    exact ⟨fits, span, fun i inside => entry.environment.platform.readGrant _ (.inr (span i inside))⟩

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

private theorem traces_agree {mapA mapB : LinuxMapping} {a b : Machine} (same : PublicEq mapA mapB a b) : callTrace mapA a = callTrace mapB b := by
  obtain ⟨ip, selector, _, bases⟩ := same
  by_cases localRecord : selected a = 0#64
  · have localB := selector.symm.trans localRecord
    obtain ⟨ctx, state⟩ := bases localRecord
    simp only [callTrace, localRecord, localB, if_true, ip, ctx, state]
  · have nonlocalB : selected b ≠ 0#64 := fun h => localRecord (selector.trans h)
    simp only [callTrace, nonlocalB, if_false, ip, selector]

private theorem outputs_agree {mapA mapB : LinuxMapping} {a b : Machine} (same : LeaseAgreement mapA mapB a b) : outcome mapA a = outcome mapB b := by
  obtain ⟨⟨_, selector, _, bases⟩, localLen, slotLen⟩ := same
  by_cases localRecord : selected a = 0#64
  · have localB := selector.symm.trans localRecord
    obtain ⟨_, state⟩ := bases localRecord
    change (if selected a = 0#64 then
      (stateBase mapA a + 192#64, mappedBytes mapA (stateBase mapA a + 184#64) 8) else _) =
      (if selected b = 0#64 then
      (stateBase mapB b + 192#64, mappedBytes mapB (stateBase mapB b + 184#64) 8) else _)
    rw [if_pos localRecord, if_pos localB, localLen localRecord, state]
  · have nonlocalB : selected b ≠ 0#64 := fun h => localRecord (selector.trans h)
    change (if selected a = 0#64 then _ else
      (selected a + 144#64, mappedBytes mapA (selected a + 136#64) 8)) =
      (if selected b = 0#64 then _ else
      (selected b + 144#64, mappedBytes mapB (selected b + 136#64) 8))
    rw [if_neg localRecord, if_neg nonlocalB, slotLen localRecord, selector]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.1
  abi _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found => permitted_fetch entry run event found, result_borrow entry⟩
    rw [(post entry run).1]
    exact permitted_read entry
  termination _ _ entry := by
    obtain ⟨final, actual, returned, _⟩ := canonical_replay entry
    exact ⟨⟨final, _, ⟨actual.raw, returned⟩, trace_bound _ _⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨traceA, ar, af⟩ := post aEntry aRun
    obtain ⟨traceB, br, bf⟩ := post bEntry bRun
    have agreement := congrArg (fun (r : Address × Address) => (some r.1, some r.2)) (outputs_agree same)
    exact ⟨af.memory, bf.memory, traceA.trans ((traces_agree same.1).trans traceB.symm),
      ar.trans (agreement.trans br.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun :=
    (post aEntry aRun).1.trans ((traces_agree same).trans (post bEntry bRun).1.symm)
  disclosure _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨traceA, ar, af⟩ := post aEntry aRun
    obtain ⟨traceB, br, bf⟩ := post bEntry bRun
    have agreement := congrArg (fun (r : Address × Address) => (some r.1, some r.2)) same.2
    exact ⟨traceA.trans ((traces_agree same.1).trans traceB.symm), af.memory, bf.memory,
      ar.trans (agreement.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model)
      ((post aEntry aRun).1.trans ((traces_agree same).trans (post bEntry bRun).1.symm))⟩
  effects _ _ _ _ entry run := by
    have saved := (prefix_info entry run).2
    exact ⟨saved.memory, saved.tags, saved.output⟩

end Discv5.Requirements.ResultRecord.RISCV64

namespace RISCV64.discv5_result_record

theorem equal : Discv5.Requirements.ResultRecord.RISCV64.Expected :=
  Discv5.Requirements.ResultRecord.RISCV64.verified

end RISCV64.discv5_result_record
