import Requirements.Discv5ResultRecordX86_64
import Proofs.Discv5ResultRecordX86_64Run

namespace Discv5.Requirements.ResultRecord.X86_64

open X86 Discv5.Baseline Discv5.Model.ResultRecord.X86_64 Discv5.Reference.ResultRecord

set_option maxRecDepth 8000

private theorem trace_bound (s : Cpu) : (callTrace s).length ≤ bound := by
  unfold callTrace
  split <;> simp [bound]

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

private theorem site_bounds : ∀ site : Fin 9,
    0 < (instructionAt site).len ∧ offsets[site.val]! + (instructionAt site).len ≤ 39 := by
  decide +kernel

private theorem fetch_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 9) (i : Nat) (inside : i < (instructionAt site).len) :
    (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      authority.exec (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      canonical (sitePC s.rip site + BitVec.ofNat 64 i) = true := by
  have limit := (site_bounds site).2
  have contained : (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply region_offset _ entry.codeValid
    change offsets[site.val]! + i < 39
    omega
  exact ⟨contained, entry.codeExecutable _ contained⟩

private theorem posted_site {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 9) : canonical (sitePC s.rip site) = true := by
  simpa using (fetch_grant entry site 0 (site_bounds site).1).2.2

private theorem witnessed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ∃ final, FramedReplay s.rip s (callTrace s) final ∧ final.rip = link s ∧
      final.regs.rsp = stack s + 8#64 ∧ returnPair final = outcome s :=
  call_run ⟨entry.loaded, (BitVec.add_zero _).symm, entry.live⟩ (posted_site entry 6) entry.returnCanonical

private theorem match_prefix {base link : Address} {s final reached : Cpu}
    {trace other : List Observation} (outside : ∀ site : Fin 9, link ≠ sitePC base site)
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

private theorem prefix_info {authority : Authority} {s reached : Cpu} {trace : List Observation}
    (entry : Entry authority s) (run : Replay s.rip s trace reached) :
    trace.length ≤ bound ∧ Preserves s reached ∧ reached.ms = none := by
  obtain ⟨_, actual, returned, _⟩ := witnessed entry
  obtain ⟨limited, frame, _⟩ := match_prefix entry.returnOutside actual returned run
  exact ⟨Nat.le_trans limited (trace_bound s), frame, frame.live.trans entry.live⟩

private theorem post {authority : Authority} {s final : Cpu} {trace : List Observation}
    (entry : Entry authority s) (run : Completed s final trace) :
    trace = callTrace s ∧ returnPair final = outcome s ∧
      Preserves s final ∧ final.regs.rsp = stack s + 8#64 := by
  obtain ⟨_, actual, returned, stack, result⟩ := witnessed entry
  obtain ⟨_, kept, completion⟩ := match_prefix entry.returnOutside actual returned run.1
  obtain ⟨traceEq, finalEq⟩ := completion run.2
  exact ⟨traceEq.symm, finalEq ▸ result, kept, finalEq ▸ stack⟩

private theorem offset_span (region : Region) (valid : region.Valid) (offset width : Nat)
    (bound : offset + width ≤ region.size) :
    ∀ i < width, region.Contains (region.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset region valid _ (by omega)

private theorem read_grant {authority : Authority} {region : Region} {address : Address} {width : Nat}
    (permitted : Readable authority region) (span : Span region address width) :
    Authorized authority address width :=
  fun i inside => permitted _ (span i inside)

private theorem allowed_read {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (read : DataRead) (found : read ∈ (callTrace s).filterMap Prod.snd) :
    ReadAllowed authority s read := by
  have stackAllowed : ReadAllowed authority s (.returnWord (stack s)) := by
    have exactSpan : Span (stackExtent s) (stack s) 8 := by
      intro i inside
      exact region_offset _ entry.stackValid i inside
    exact ⟨rfl, exactSpan, read_grant entry.stackRead exactSpan⟩
  by_cases localRecord : selected s = 0#64
  · have observed : read = .input (scratch s + 8#64) 8 ∨ read = .input (stateBase s + 184#64) 8 ∨
        read = .returnWord (stack s) := by
      simpa [callTrace, localRecord, List.filterMap_cons] using found
    obtain ⟨context, state⟩ := entry.localValid localRecord
    obtain ⟨ctxRead, stateRead⟩ := entry.localRead localRecord
    rcases observed with rfl | rfl | rfl
    · have span : Span (contextExtent s) (scratch s + 8#64) 8 :=
        offset_span (contextExtent s) context 8 8 (by change 16 ≤ 16; decide)
      exact ⟨rfl, read_grant ctxRead span, by rw [if_pos localRecord]; exact .inl span⟩
    · have span : Span (stateExtent s) (stateBase s + 184#64) 8 :=
        offset_span (stateExtent s) state 184 8 (by change 192 ≤ 492; decide)
      exact ⟨rfl, read_grant stateRead span, by rw [if_pos localRecord]; exact .inr span⟩
    · exact stackAllowed
  · have observed : read = .input (selected s + 136#64) 8 ∨ read = .returnWord (stack s) := by
      simpa [callTrace, localRecord, List.filterMap_cons] using found
    rcases observed with rfl | rfl
    · have span : Span (slotExtent s) (selected s + 136#64) 8 :=
        offset_span (slotExtent s) (entry.slotValid localRecord) 136 8 (by change 144 ≤ 448; decide)
      exact ⟨rfl, read_grant (entry.slotRead localRecord) span, by rwa [if_neg localRecord]⟩
    · exact stackAllowed

private theorem result_borrow {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ResultBorrow authority s (outcome s) := by
  by_cases localRecord : selected s = 0#64
  · have fits := entry.localLength localRecord
    have value : outcome s = (stateBase s + 192#64, s.mem.readSize .q (stateBase s + 184#64)) := by
      simp [outcome, access, localRecord, stateBase, statePointerOffset, localLengthOffset, localRecordOffset]
    rw [value]
    have span : Span (stateExtent s) (stateBase s + 192#64) (s.mem.readSize .q (stateBase s + 184#64)).toNat := by
      intro i inside
      exact offset_span (stateExtent s) (entry.localValid localRecord).2 192 capacity
        (by change 492 ≤ 492; decide) i (Nat.lt_of_lt_of_le inside fits)
    exact ⟨fits, read_grant (entry.localRead localRecord).2 span,
      by rw [if_pos localRecord]; exact span⟩
  · have fits := entry.slotLength localRecord
    have value : outcome s = (selected s + 144#64, s.mem.readSize .q (selected s + 136#64)) := by
      simp [outcome, access, localRecord, slotLengthOffset, slotRecordOffset]
    rw [value]
    have span : Span (slotExtent s) (selected s + 144#64) (s.mem.readSize .q (selected s + 136#64)).toNat := by
      intro i inside
      exact offset_span (slotExtent s) (entry.slotValid localRecord) 144 capacity
        (by change 444 ≤ 448; decide) i (Nat.lt_of_lt_of_le inside fits)
    exact ⟨fits, read_grant (entry.slotRead localRecord) span,
      by rw [if_neg localRecord]; exact span⟩

private theorem fetch_site {base : Address} {s final : Cpu} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 9, event.1 = sitePC base site := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem traces_agree {a b : Cpu} (same : PublicEq a b) : callTrace a = callTrace b := by
  obtain ⟨ip, selector, _, sp, bases⟩ := same
  by_cases localRecord : selected a = 0#64
  · have localB := selector.symm.trans localRecord
    obtain ⟨ctx, state⟩ := bases localRecord
    simp only [callTrace, localRecord, localB, if_true, ip, ctx, state, sp]
  · have nonlocalB : selected b ≠ 0#64 := fun h => localRecord (selector.trans h)
    simp only [callTrace, nonlocalB, if_false, ip, selector, sp]

private theorem outputs_agree {a b : Cpu} (same : LeaseAgreement a b) : outcome a = outcome b := by
  obtain ⟨⟨_, selector, _, _, bases⟩, localLen, slotLen⟩ := same
  by_cases localRecord : selected a = 0#64
  · have localB := selector.symm.trans localRecord
    obtain ⟨_, state⟩ := bases localRecord
    change (if selected a = 0#64 then
      (stateBase a + 192#64, a.mem.readSize .q (stateBase a + 184#64)) else _) =
      (if selected b = 0#64 then
      (stateBase b + 192#64, b.mem.readSize .q (stateBase b + 184#64)) else _)
    rw [if_pos localRecord, if_pos localB, localLen localRecord, state]
  · have nonlocalB : selected b ≠ 0#64 := fun h => localRecord (selector.trans h)
    change (if selected a = 0#64 then _ else
      (selected a + 144#64, a.mem.readSize .q (selected a + 136#64))) =
      (if selected b = 0#64 then _ else
      (selected b + 144#64, b.mem.readSize .q (selected b + 136#64)))
    rw [if_neg localRecord, if_neg nonlocalB, slotLen localRecord, selector]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.1
  abi _ _ _ _ entry run := ⟨run.2, (post entry run).2.2⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, ?_, ?_⟩
    · rw [(post entry run).1]
      exact allowed_read entry
    · intro event found
      obtain ⟨site, address⟩ := fetch_site run.1 found
      exact ⟨site, address, address.symm ▸ fetch_grant entry site⟩
    · rw [(post entry run).2.1]
      exact result_borrow entry
  termination _ _ entry := by
    obtain ⟨final, actual, returned, _⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨actual.raw, returned⟩, trace_bound _⟩,
      fun _ _ run => (prefix_info entry run).1⟩
  concurrency _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨traceA, ar, af, _⟩ := post aEntry aRun
    obtain ⟨traceB, br, bf, _⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traceA.trans ((traces_agree same.1).trans traceB.symm),
      ar.trans ((outputs_agree same).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun :=
    (post aEntry aRun).1.trans ((traces_agree same).trans (post bEntry bRun).1.symm)
  disclosure _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨traceA, ar, af, _⟩ := post aEntry aRun
    obtain ⟨traceB, br, bf, _⟩ := post bEntry bRun
    exact ⟨traceA.trans ((traces_agree same.1).trans traceB.symm), af.memory, bf.memory,
      ar.trans (same.2.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model)
      ((post aEntry aRun).1.trans ((traces_agree same).trans (post bEntry bRun).1.symm))⟩
  effects _ _ _ _ entry run := (prefix_info entry run).2.1

end Discv5.Requirements.ResultRecord.X86_64

namespace X86_64.discv5_result_record

theorem equal : Discv5.Requirements.ResultRecord.X86_64.Expected :=
  Discv5.Requirements.ResultRecord.X86_64.verified

end X86_64.discv5_result_record
