import Requirements.Discv5MsgFieldX86_64
import Proofs.Discv5MsgFieldX86_64Trace

namespace Discv5.Requirements.MsgField.X86_64

open X86 Discv5.Baseline Discv5.Model.MsgField.X86_64 Discv5.Reference.MsgField

set_option maxRecDepth 8000

private def expectedTrace (s : Cpu) (layout : Layout) : List Observation :=
  startTrace s ++ loopTrace s.rip (tableBase s) (stack s) 1 layout.childSpans (argument s).toNat

private theorem trace_bound {authority : Authority} {s : Cpu} {layout : Layout} (entry : Entry authority s layout) :
    (expectedTrace s layout).length ≤ bound := by
  have loop := loopTrace_bound s.rip (tableBase s) (stack s) 1 (argument s).toNat layout.childSpans
  have widths := sum_positive entry.layoutValid.2
  have total := entry.layoutValid.1
  change 1 + layout.childSpans.sum ≤ capacity at total
  simp only [expectedTrace, List.length_append, startTrace, List.length_cons, List.length_nil]
  unfold bound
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

private theorem site_bounds : ∀ site : Fin 16,
    0 < (instructionAt site).len ∧ offsets[site.val]! + (instructionAt site).len ≤ 52 := by
  decide +kernel

private theorem fetch_grant {authority : Authority} {s : Cpu} {layout : Layout} (entry : Entry authority s layout)
    (site : Fin 16) (i : Nat) (inside : i < (instructionAt site).len) :
    (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      authority.exec (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      canonical (sitePC s.rip site + BitVec.ofNat 64 i) = true := by
  have limit := (site_bounds site).2
  have contained : (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply region_offset _ entry.codeValid
    change offsets[site.val]! + i < 52
    omega
  exact ⟨contained, entry.codeExecutable _ contained⟩

private theorem posted_site {authority : Authority} {s : Cpu} {layout : Layout} (entry : Entry authority s layout)
    (site : Fin 16) : canonical (sitePC s.rip site) = true := by
  simpa using (fetch_grant entry site 0 (site_bounds site).1).2.2

private theorem witnessed {authority : Authority} {s : Cpu} {layout : Layout} (entry : Entry authority s layout) :
    ∃ final, FramedReplay s.rip s (expectedTrace s layout) final ∧
      final.rip = link s ∧ final.regs.rax = referenceResult s layout ∧
      final.regs.rsp = stack s + 8#64 := by
  have start : Cursor s.rip 0 s := ⟨entry.loaded, (BitVec.add_zero _).symm, entry.live⟩
  obtain ⟨p, introRun, introCursor, introRegs, introStack⟩ := prologue start layout.records entry.rootCount
  have safeReturn : canonical (p.mem.readSize .q p.regs.rsp) = true := by
    rw [introRun.kept.memory, introStack]
    exact entry.returnCanonical
  obtain ⟨final, run, returned, stackDelta, value⟩ :=
    walk (memory := s.mem) layout.childSpans 1 (argument s).toNat rfl
      entry.layoutValid.1 (argument s).isLt entry.layoutValid.2 entry.childCounts
      introCursor introRun.kept.memory introRegs (posted_site entry) safeReturn
  rw [introStack] at run stackDelta returned
  rw [introRun.kept.memory] at returned
  refine ⟨final, introRun.trans run, returned, ?_, stackDelta⟩
  rw [value, field_eq]
  rfl

private theorem match_prefix {base link : Address} {s final reached : Cpu}
    {trace other : List Observation} (outside : ∀ site : Fin 16, link ≠ sitePC base site)
    (run : FramedReplay base s trace final) (returned : final.rip = link)
    (prefixRun : Replay base s other reached) :
    other.length ≤ trace.length ∧ Preserves s reached ∧
      (reached.rip = link → trace = other ∧ final = reached) := by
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

private theorem prefix_info {authority : Authority} {s reached : Cpu} {layout : Layout} {trace : List Observation}
    (entry : Entry authority s layout) (run : Replay s.rip s trace reached) :
    trace.length ≤ bound ∧ Preserves s reached ∧ reached.ms = none := by
  obtain ⟨_, actual, returned, _⟩ := witnessed entry
  obtain ⟨limited, frame, _⟩ := match_prefix entry.returnOutside actual returned run
  exact ⟨Nat.le_trans limited (trace_bound entry), frame, frame.live.trans entry.live⟩

private theorem post {authority : Authority} {s final : Cpu} {layout : Layout} {trace : List Observation}
    (entry : Entry authority s layout) (run : Completed s final trace) :
    trace = expectedTrace s layout ∧ final.regs.rax = referenceResult s layout ∧
      Preserves s final ∧ final.regs.rsp = stack s + 8#64 := by
  obtain ⟨_, actual, returned, result, stack⟩ := witnessed entry
  obtain ⟨_, kept, completion⟩ := match_prefix entry.returnOutside actual returned run.1
  obtain ⟨traceEq, finalEq⟩ := completion run.2
  exact ⟨traceEq.symm, finalEq ▸ result, kept, finalEq ▸ stack⟩

private theorem permitted_read {authority : Authority} {s : Cpu} {layout : Layout}
    (entry : Entry authority s layout) (read : DataRead)
    (found : read ∈ (expectedTrace s layout).filterMap Prod.snd) :
    ReadAllowed authority s layout read := by
  simp only [expectedTrace, startTrace, List.filterMap_cons,
    List.cons_append, List.nil_append, List.mem_cons] at found
  have slotAllowed (j : Nat) (inside : j < layout.records) :
      ReadAllowed authority s layout (.input (recordAddress (tableBase s) j + 24#64) 8) := by
    have span : Span (recordExtent s layout) (recordAddress (tableBase s) j + 24#64) 8 := by
      intro i within
      simp only [recordAddress, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply region_offset (recordExtent s layout) entry.recordsValid
      change 32 * j + (24 + i) < 32 * layout.records
      omega
    exact ⟨rfl, .inr span, fun i inside => entry.recordsRead _ (span i inside)⟩
  rcases found with context | root | slot
  · subst read
    have span : Span (headerExtent s) (header s + 8#64) 8 := by
      intro i within
      change (headerExtent s).Contains (header s + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact region_offset _ entry.headerValid (8+i) (by change 8+i < 24; omega)
    exact ⟨rfl, .inl span, fun i inside => entry.headerRead _ (span i inside)⟩
  · subst read
    simpa [recordAddress] using slotAllowed 0 (by unfold Layout.records; omega)
  · rcases loopTrace_reads s.rip (tableBase s) (stack s) layout.childSpans 1
      (argument s).toNat layout.records rfl entry.layoutValid.2 read slot with ret | ⟨j, inside, record⟩
    · subst read
      have span : Span (stackExtent s) (stack s) 8 := by
        intro i inside
        exact region_offset _ entry.stackValid i inside
      exact ⟨rfl, span, fun i inside => entry.stackRead _ (span i inside)⟩
    · subst read
      exact slotAllowed j inside

private theorem fetch_site {base : Address} {s final : Cpu} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 16, event.1 = sitePC base site := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem traces_agree {authorityA authorityB : Authority} {a b af bf : Cpu}
    {la lb : Layout} {x y : List Observation} (leftEntry : Entry authorityA a la)
    (rightEntry : Entry authorityB b lb) (same : PublicEq a b la lb)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, context, table, index, _, stack, layout⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold expectedTrace startTrace
  rw [ip, context, table, index, layout]
  exact congrArg (fun p => _ ++ loopTrace b.rip (tableBase b) p 1 lb.childSpans (argument b).toNat) stack

private theorem reference_agrees {a b : Cpu} {la lb : Layout} (same : PublicEq a b la lb) :
    referenceResult a la = referenceResult b lb := by
  obtain ⟨_, _, table, index, _, _, layout⟩ := same
  rw [referenceResult, referenceResult, table, index, layout]

theorem verified : Expected where
  reference _ s children _ _ entry run := by
    rw [← ethlib_address_eq]
    exact (post entry run).2.1
  abi _ _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, ?_⟩
    · rw [(post entry run).1]
      exact permitted_read entry
    · intro event found
      obtain ⟨site, address⟩ := fetch_site run.1 found
      exact ⟨site, address, address.symm ▸ fetch_grant entry site⟩
  termination _ _ _ entry := by
    obtain ⟨final, actual, returned, _⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨actual.raw, returned⟩, trace_bound entry⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af, _⟩ := post aEntry aRun
    obtain ⟨_, br, bf, _⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traces_agree aEntry bEntry same aRun bRun,
      ar.trans ((reference_agrees same).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af, _⟩ := post aEntry aRun
    obtain ⟨_, br, bf, _⟩ := post bEntry bRun
    exact ⟨traces_agree aEntry bEntry same.1 aRun bRun, af.memory, bf.memory,
      ar.trans (same.2.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model) (traces_agree aEntry bEntry same aRun bRun)⟩
  effects _ _ _ _ _ entry run := (prefix_info entry run).2.1

end Discv5.Requirements.MsgField.X86_64

namespace X86_64.discv5_msg_field

theorem equal : Discv5.Requirements.MsgField.X86_64.Expected :=
  Discv5.Requirements.MsgField.X86_64.verified

end X86_64.discv5_msg_field
