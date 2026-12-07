import Requirements.Discv5NodeCountRISCV64
import Proofs.Discv5NodeCountRISCV64Trace

namespace Discv5.Requirements.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeCount.RISCV64
open Discv5.Reference.NodeCount
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 20000

private def expectedTrace (mapping : LinuxMapping) (s : Machine) : List Observation :=
  startTrace s ++ scanTrace (pc s) (tableBase mapping s) (slotAt mapping (tableBase mapping s))
    (bucket s) (kind s) 0 slots ++ noReads (pc s) [25, 26, 27]

private theorem trace_bound (mapping : LinuxMapping) (s : Machine) :
    (expectedTrace mapping s).length ≤ bound := by
  have scan := scanTrace_bound (pc s) (tableBase mapping s) (slotAt mapping (tableBase mapping s))
    (bucket s) (kind s) 0 slots
  simp only [expectedTrace, List.length_append, startTrace, noReads, List.length_map,
    List.length_cons, List.length_nil]
  unfold bound
  omega

private theorem slot_nonzero {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) (i : Nat) (inside : i < slots) :
    slotAddress (tableBase mapping s) i ≠ 0#64 := by
  have valid := entry.tableValid
  change (tableBase mapping s).toNat + slots * slotSize ≤ 2^64 at valid
  have positive : 0 < (tableBase mapping s).toNat := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact entry.tableNonzero (BitVec.eq_of_toNat_eq zero)
  intro zero
  have address := congrArg BitVec.toNat zero
  unfold slotAddress slotSize at address
  unfold slotSize slots at valid
  unfold slots at inside
  have offsetFits : 448 * i < 2 ^ 64 := by omega
  have sumFits : (tableBase mapping s).toNat + 448 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add,
    Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt sumFits] at address
  omega

private theorem contextSpan {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    Span (scratchExtent s) (scratchRead s) 8 := by
  intro i inside
  change (scratchExtent s).Contains (scratch s + 8#64 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  exact region_contains_offset _ entry.scratchValid (8 + i) (by change 8 + i < 16; omega)

private theorem slotSpan {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s)
    (i offset width : Nat) (inside : i < slots) (within : offset + width ≤ slotSize) :
    Span (tableExtent mapping s)
      (slotAddress (tableBase mapping s) i + BitVec.ofNat 64 offset) width := by
  intro j jIn
  simp only [slotAddress, slotSize, BitVec.add_assoc]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply region_contains_offset _ entry.tableValid
  change 448 * i + (offset + j) < 442 * 448
  have index : i < 442 := inside
  have widthBound : offset + width ≤ 448 := within
  omega

private theorem stamp_align {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) (i : Nat) :
    (slotAddress (tableBase mapping s) i + 120#64).toNat % 8 = 0 := by
  have aligned := entry.tableAligned
  simp only [slotAddress, slotSize, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem canonical_replay {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    ∃ final, FramedReplay (pc s) s (expectedTrace mapping s) final ∧
      final.regs.get? .PC = some (link s) ∧ returnValues final = referenceResult mapping s := by
  have start : Cursor s (pc s) 0 s := by
    refine ⟨?_, Preserves.refl _⟩
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.atPC
  obtain ⟨p, introRun, introCursor, introRegs⟩ :=
    prologue entry.environment start entry.scratchRegister entry.bucketRegister entry.kindRegister
      (.inl (contextSpan entry)) entry.scratchAligned
  have lease : TableLease (scratchExtent s) (tableExtent mapping s) (tableBase mapping s) :=
    ⟨fun i inside => .inr (slotSpan entry i 104 1 inside (by decide)),
      fun i inside => .inr (slotSpan entry i 105 1 inside (by decide)),
      fun i inside => ⟨.inr (slotSpan entry i 120 8 inside (by decide)), stamp_align entry i⟩,
      slot_nonzero entry⟩
  obtain ⟨middle, scan, scanCursor, scanRegs⟩ :=
    scan_to_end entry.environment 0 slots rfl introCursor lease introRegs
  obtain ⟨final, ending, returned, tally, free, oldest⟩ :=
    epilogue entry.environment scanCursor scanRegs entry.returnRegister entry.returnAligned
  refine ⟨final, (introRun.trans scan).trans ending, returned, ?_⟩
  unfold returnValues referenceResult
  dsimp only
  rw [tally, free, oldest]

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
    trace = expectedTrace mapping s ∧ returnValues final = referenceResult mapping s ∧ Preserves s final := by
  obtain ⟨_, expected, returned, result⟩ := canonical_replay entry
  obtain ⟨_, frame, completed⟩ := match_prefix entry.returnOutside expected returned run.1
  obtain ⟨sameTrace, sameFinish⟩ := completed run.2
  exact ⟨sameTrace.symm, sameFinish ▸ result, frame⟩

private theorem permitted_read {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s)
    (read : Address × Nat)
    (found : read ∈ (expectedTrace mapping s).filterMap Observation.data) :
    (read.2 = 1 ∨ read.2 = 8) ∧
      authorizes (scratchExtent s) (tableExtent mapping s) read.1 read.2 ∧
      ∀ i < read.2, mapping.readable (read.1 + BitVec.ofNat 64 i) := by
  simp only [expectedTrace, List.filterMap_append, List.append_nil, startTrace, observationAt,
    List.filterMap_cons, noReads_empty, List.mem_append, List.mem_singleton] at found
  rcases found with context | data
  · subst read
    exact ⟨.inr rfl, .inl (contextSpan entry),
      fun i inside => entry.environment.platform.readGrant _ (.inl (contextSpan entry i inside))⟩
  · obtain ⟨i, inside, mark | label | age⟩ :=
      scanTrace_reads (pc s) (tableBase mapping s) (slotAt mapping (tableBase mapping s))
        (bucket s) (kind s) 0 slots (by simp) read data
    · subst read
      have span := slotSpan entry i 104 1 inside (by decide)
      exact ⟨.inl rfl, .inr span, fun j width => entry.environment.platform.readGrant _ (.inr (span j width))⟩
    · subst read
      have span := slotSpan entry i 105 1 inside (by decide)
      exact ⟨.inl rfl, .inr span, fun j width => entry.environment.platform.readGrant _ (.inr (span j width))⟩
    · subst read
      have span := slotSpan entry i 120 8 inside (by decide)
      exact ⟨.inr rfl, .inr span, fun j width => entry.environment.platform.readGrant _ (.inr (span j width))⟩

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

private theorem traces_agree {mappingA mappingB : LinuxMapping} {a b af bf : Machine}
    {x y : List Observation} (leftEntry : Entry mappingA a) (rightEntry : Entry mappingB b)
    (same : PublicEq mappingA mappingB a b) (first : Completed a af x) (second : Completed b bf y) :
    x = y := by
  obtain ⟨ip, context, table, bkt, filter, _, words⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold expectedTrace startTrace scratchRead
  rw [← ip, ← context, ← table, ← bkt, ← filter]
  have agree : ∀ i < slots, slotAt mappingA (tableBase mappingA a) i =
      slotAt mappingB (tableBase mappingA a) i := by
    intro i inside
    exact (words i inside).trans (congrArg (fun t => slotAt mappingB t i) table.symm)
  have scanEq := scanTrace_congr (base := pc a) (table := tableBase mappingA a)
    (bucket := bucket a) (kind := kind a) 0 slots (Nat.le_refl slots) agree
  exact congrArg (fun trace => (observationAt (pc a) (siteAt 0) (some (scratch a + 8#64, 8)) ::
    noReads (pc a) [1, 2, 3, 4, 5, 6, 7]) ++ trace ++ noReads (pc a) [25, 26, 27]) scanEq

private theorem reference_agrees {mapA mapB : LinuxMapping} {a b : Machine} (same : LeaseAgreement mapA mapB a b) :
    referenceResult mapA a = referenceResult mapB b := by
  obtain ⟨_, _, table, bkt, filter, _, words⟩ := same
  have result := scanSlots_congr (bucket := bucket a) (kind := kind a) (n := slots) words
  change count (slotAt mapA (tableBase mapA a)) (bucket a) (kind a) =
    count (slotAt mapB (tableBase mapB b)) (bucket a) (kind a) at result
  unfold referenceResult
  dsimp only
  rw [← bkt, ← filter, result, table]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.1
  abi _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found => permitted_fetch entry run event found⟩
    rw [(post entry run).1]
    exact permitted_read entry
  termination _ _ entry := by
    obtain ⟨final, actual, returned, _⟩ := canonical_replay entry
    exact ⟨⟨final, _, ⟨actual.raw, returned⟩, trace_bound _ _⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traces_agree aEntry bEntry same aRun bRun,
      ar.trans ((reference_agrees same).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨traces_agree aEntry bEntry same.1 aRun bRun, af.memory, bf.memory,
      ar.trans (same.2.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model) (traces_agree aEntry bEntry same aRun bRun)⟩
  effects _ _ _ _ entry run := by
    have saved := (prefix_info entry run).2
    exact ⟨saved.memory, saved.tags, saved.output⟩

end Discv5.Requirements.NodeCount.RISCV64

namespace RISCV64.discv5_node_count

theorem equal : Discv5.Requirements.NodeCount.RISCV64.Expected :=
  Discv5.Requirements.NodeCount.RISCV64.verified

end RISCV64.discv5_node_count
