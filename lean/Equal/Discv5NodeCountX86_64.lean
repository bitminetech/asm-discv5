import Requirements.Discv5NodeCountX86_64
import Proofs.Discv5NodeCountX86_64Trace

namespace Discv5.Requirements.NodeCount.X86_64

open X86 Discv5.Baseline Discv5.Model.NodeCount.X86_64 Discv5.Reference.NodeCount

set_option maxRecDepth 8000

private def expectedTrace (s : Cpu) : List Observation :=
  startTrace s ++ scanTrace s.rip (tableBase s) (slotAt s.mem (tableBase s))
    (bucket s) (kind s) 0 slots ++ endTrace s.rip (stack s)

private theorem trace_bound (s : Cpu) : (expectedTrace s).length ≤ bound := by
  have scan := scanTrace_bound s.rip (tableBase s) (slotAt s.mem (tableBase s))
    (bucket s) (kind s) 0 slots
  simp only [expectedTrace, List.length_append, startTrace, endTrace, noReads, List.length_map,
    List.length_cons, List.length_nil]
  unfold bound
  omega

private theorem slot_nonzero {authority : Authority} {s : Cpu} (entry : Entry authority s) (i : Nat) (inside : i < slots) :
    slotAddress (tableBase s) i ≠ 0#64 := by
  have valid := entry.tableValid
  change (tableBase s).toNat + slots * slotSize ≤ 2^64 at valid
  have positive : 0 < (tableBase s).toNat := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact entry.tableNonzero (BitVec.eq_of_toNat_eq zero)
  intro zero
  have address := congrArg BitVec.toNat zero
  unfold slotAddress slotSize at address
  unfold slotSize slots at valid
  unfold slots at inside
  have offsetFits : 448 * i < 2 ^ 64 := by omega
  have sumFits : (tableBase s).toNat + 448 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add,
    Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt sumFits] at address
  omega

private theorem region_offset (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  have addressBound : r.base.toNat + i < 2 ^ 64 := by omega
  have offsetBound : i < 2 ^ 64 := by omega
  have address : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt addressBound]
  change r.base.toNat ≤ _ ∧ _ < r.base.toNat + r.size
  rw [address]
  omega

private theorem site_bounds : ∀ site : Fin 31,
    0 < (instructionAt site).len ∧ offsets[site.val]! + (instructionAt site).len ≤ 99 := by
  decide +kernel

private theorem fetch_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 31) (i : Nat) (inside : i < (instructionAt site).len) :
    (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      authority.exec (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      canonical (sitePC s.rip site + BitVec.ofNat 64 i) = true := by
  have limit := (site_bounds site).2
  have contained : (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply region_offset _ entry.codeValid
    change offsets[site.val]! + i < 99
    omega
  exact ⟨contained, entry.codeExecutable _ contained⟩

private theorem posted_site {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 31) : canonical (sitePC s.rip site) = true := by
  simpa using (fetch_grant entry site 0 (site_bounds site).1).2.2

private theorem witnessed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ∃ final, FramedReplay s.rip s (expectedTrace s) final ∧
      final.rip = continuation s ∧ returnValues final = referenceResult s ∧
      final.regs.rsp = stack s + 8#64 := by
  have start : Cursor s.rip 0 s := ⟨entry.loaded, (BitVec.add_zero _).symm, entry.live⟩
  obtain ⟨p, introRun, introCursor, introRegs, introStack⟩ := prologue start
  obtain ⟨q, scan, scanCursor, scanRegs, qStack⟩ :=
    scan_to_end (memory := s.mem) 0 slots rfl introCursor introRun.kept.memory
      (slot_nonzero entry) (posted_site entry) introRegs
  have sameStack : q.regs.rsp = stack s := qStack.trans introStack
  have sameMemory := scan.kept.memory.trans introRun.kept.memory
  have canon : canonical (q.mem.readSize .q q.regs.rsp) = true := by
    rw [sameMemory, sameStack]
    exact entry.returnCanonical
  obtain ⟨final, endRun, returned, finalStack, tally, free, oldest⟩ := epilogue scanCursor scanRegs canon
  rw [sameStack] at endRun finalStack
  rw [sameStack, sameMemory] at returned
  refine ⟨final, (introRun.trans scan).trans endRun, returned, ?_, finalStack⟩
  unfold returnValues referenceResult
  dsimp only
  rw [tally, free, oldest]
  rfl

private theorem match_prefix {base continuation : Address} {s final reached : Cpu}
    {trace other : List Observation} (outside : ∀ site : Fin 31, continuation ≠ sitePC base site)
    (run : FramedReplay base s trace final) (returned : final.rip = continuation)
    (prefixRun : Replay base s other reached) :
    other.length ≤ trace.length ∧ Preserves s reached ∧
      (reached.rip = continuation → trace = other ∧ final = reached) := by
  induction run generalizing reached other with
  | done s =>
    cases prefixRun with
    | done => exact ⟨Nat.le_refl _, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | next site here => exact False.elim (outside site (returned.symm.trans here))
  | @next s after final event tail first frame _ ih =>
    cases first with
    | next site here live fetch ending =>
      cases ending
      cases prefixRun with
      | done =>
        exact ⟨Nat.zero_le _, rfl, fun finished => False.elim (outside site (finished.symm.trans here))⟩
      | next otherSite _ _ otherFetch rest =>
        have op := Option.some.inj (fetch.symm.trans otherFetch)
        have state : step (instructionAt site) s = step (instructionAt otherSite) s := congrArg (fun i => step i s) op
        obtain ⟨bound, saved, doneEq⟩ := ih returned (state.symm ▸ rest)
        refine ⟨Nat.succ_le_succ bound, frame.trans saved, fun finished => ?_⟩
        obtain ⟨same, finishEq⟩ := doneEq finished
        exact ⟨by rw [op, same], finishEq⟩

private theorem prefix_info {authority : Authority} {s reached : Cpu} {trace : List Observation}
    (entry : Entry authority s) (run : Replay s.rip s trace reached) :
    trace.length ≤ bound ∧ Preserves s reached ∧ reached.ms = none := by
  obtain ⟨_, actual, returned, _⟩ := witnessed entry
  obtain ⟨limited, frame, _⟩ := match_prefix entry.returnOutside actual returned run
  exact ⟨Nat.le_trans limited (trace_bound s), frame, frame.live.trans entry.live⟩

private theorem post {authority : Authority} {s final : Cpu} {trace : List Observation}
    (entry : Entry authority s) (run : Completed s final trace) :
    trace = expectedTrace s ∧ returnValues final = referenceResult s ∧
      Preserves s final ∧ final.regs.rsp = stack s + 8#64 := by
  obtain ⟨_, actual, returned, result, stack⟩ := witnessed entry
  obtain ⟨_, kept, completion⟩ := match_prefix entry.returnOutside actual returned run.1
  obtain ⟨traceEq, finalEq⟩ := completion run.2
  exact ⟨traceEq.symm, finalEq ▸ result, kept, finalEq ▸ stack⟩

private theorem allowed_read {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (read : DataRead) (found : read ∈ (expectedTrace s).filterMap Prod.snd) :
    ReadAllowed authority s read := by
  simp only [expectedTrace, List.filterMap_append, startTrace, endTrace,
    List.filterMap_cons, List.filterMap_nil, noReads_empty, List.nil_append, List.mem_append,
    List.mem_singleton] at found
  rcases found with (context | data) | cont
  · subst read
    have span : Span (scratchExtent s) (scratchRead s) 8 := by
      intro i inside
      change (scratchExtent s).Contains (scratch s + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact region_offset _ entry.scratchValid (8 + i) (by change 8 + i < 16; omega)
    exact ⟨.inr rfl, .inl span, fun i inside => entry.scratchRead _ (span i inside)⟩
  · obtain ⟨i, inside, foundRead⟩ :=
      scanTrace_reads s.rip (tableBase s) (slotAt s.mem (tableBase s))
        (bucket s) (kind s) 0 slots (by simp) read data
    have slotSpan (offset width : Nat) (insideSlot : offset + width ≤ 448) :
        Span (tableExtent s) (slotAddress (tableBase s) i + BitVec.ofNat 64 offset) width := by
      intro j within
      have index : i < 442 := inside
      simp only [slotAddress, slotSize, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply region_offset (tableExtent s) entry.tableValid
      change _ < 442 * 448
      omega
    rcases foundRead with marker | label | age
    · subst read
      exact ⟨.inl rfl, .inr (slotSpan 104 1 (by decide)),
        fun j within => entry.tableRead _ (slotSpan 104 1 (by decide) j within)⟩
    · subst read
      exact ⟨.inl rfl, .inr (slotSpan 105 1 (by decide)),
        fun j within => entry.tableRead _ (slotSpan 105 1 (by decide) j within)⟩
    · subst read
      exact ⟨.inr rfl, .inr (slotSpan 120 8 (by decide)),
        fun j within => entry.tableRead _ (slotSpan 120 8 (by decide) j within)⟩
  · subst read
    have span : Span (stackExtent s) (stack s) 8 := by
      intro i inside
      exact region_offset _ entry.stackValid i inside
    exact ⟨rfl, span, fun i inside => entry.stackRead _ (span i inside)⟩

private theorem fetch_site {base : Address} {s final : Cpu} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 31, event.1 = sitePC base site := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem traces_agree {authorityA authorityB : Authority} {a b af bf : Cpu}
    {x y : List Observation} (leftEntry : Entry authorityA a) (rightEntry : Entry authorityB b)
    (same : PublicEq a b) (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, context, table, bkt, filter, stackEq, _, words⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold expectedTrace startTrace scratchRead
  change ((sitePC a.rip 0, some (DataRead.input (scratch a + 8#64) 8)) :: _) ++ _ ++ _ =
    ((sitePC b.rip 0, some (DataRead.input (scratch b + 8#64) 8)) :: _) ++ _ ++ _
  rw [← ip, ← context, ← table, ← bkt, ← filter, ← stackEq]
  have agree : ∀ i < slots, slotAt a.mem (tableBase a) i = slotAt b.mem (tableBase a) i := by
    intro i inside
    exact (words i inside).trans (congrArg (fun t => slotAt b.mem t i) table.symm)
  have scanEq := scanTrace_congr (base := a.rip) (table := tableBase a)
    (bucket := bucket a) (kind := kind a) 0 slots (Nat.le_refl slots) agree
  exact congrArg (fun trace => ((sitePC a.rip 0, some (DataRead.input (scratch a + 8#64) 8)) ::
    noReads a.rip [1, 2, 3, 4, 5]) ++ trace ++ endTrace a.rip (stack a)) scanEq

private theorem reference_agrees {a b : Cpu} (same : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨_, _, table, bkt, filter, _, _, words⟩ := same
  have result := scanSlots_congr (bucket := bucket a) (kind := kind a) (n := slots) words
  change count (slotAt a.mem (tableBase a)) (bucket a) (kind a) =
    count (slotAt b.mem (tableBase b)) (bucket a) (kind a) at result
  unfold referenceResult
  dsimp only
  rw [← bkt, ← filter, result, table]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.1
  abi _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, ?_⟩
    · rw [(post entry run).1]
      exact allowed_read entry
    · intro event found
      obtain ⟨site, address⟩ := fetch_site run.1 found
      exact ⟨site, address, address.symm ▸ fetch_grant entry site⟩
  termination _ _ entry := by
    obtain ⟨final, actual, returned, _⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨actual.raw, returned⟩, trace_bound _⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af, _⟩ := post aEntry aRun
    obtain ⟨_, br, bf, _⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traces_agree aEntry bEntry same aRun bRun,
      ar.trans ((reference_agrees same).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af, _⟩ := post aEntry aRun
    obtain ⟨_, br, bf, _⟩ := post bEntry bRun
    exact ⟨traces_agree aEntry bEntry same.1 aRun bRun, af.memory, bf.memory,
      ar.trans (same.2.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model) (traces_agree aEntry bEntry same aRun bRun)⟩
  effects _ _ _ _ entry run := (prefix_info entry run).2.1

end Discv5.Requirements.NodeCount.X86_64

namespace X86_64.discv5_node_count

theorem equal : Discv5.Requirements.NodeCount.X86_64.Expected :=
  Discv5.Requirements.NodeCount.X86_64.verified

end X86_64.discv5_node_count
