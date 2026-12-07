import Requirements.Discv5MsgFieldARM64
import Proofs.Discv5MsgFieldARM64Trace

namespace Discv5.Requirements.MsgField.ARM64

set_option maxRecDepth 4000

open Arm64 Discv5.Baseline Discv5.Model.MsgField.ARM64 Discv5.Reference.MsgField

private def expectedTrace (s : State) (layout : Layout) : List Observation :=
  startTrace s ++ loopTrace s.pc (tableBase s) 1 layout.childSpans (argument s).toNat

private theorem trace_bound {s : State} {layout : Layout} (entry : Entry s layout) :
    (expectedTrace s layout).length ≤ bound := by
  have loop := loopTrace_bound s.pc (tableBase s) 1 (argument s).toNat layout.childSpans
  have widths := sum_positive entry.layoutValid.2
  have total := entry.layoutValid.1
  change 1 + layout.childSpans.sum ≤ capacity at total
  simp only [expectedTrace, List.length_append, startTrace, noReads, List.length_map,
    List.length_cons, List.length_nil]
  unfold bound
  omega

private theorem witnessed {s : State} {layout : Layout} (entry : Entry s layout) :
    ∃ final, FramedReplay s.pc s (expectedTrace s layout) final ∧
      final.pc = link s ∧ final.readReg64 (.gpr 0) = referenceResult s layout := by
  have start : Cursor s.pc 0 s := ⟨entry.loaded, (BitVec.add_zero _).symm, entry.live⟩
  obtain ⟨t, first, cursor, regs⟩ :=
    prologue start layout.records entry.headerRead (by
      simpa [recordAddress] using entry.recordsRead 0 (by unfold Layout.records; omega)) entry.rootCount
  obtain ⟨final, walked, returned, value⟩ :=
    walk (memory := s.mem) layout.childSpans 1 (argument s).toNat rfl
      entry.layoutValid.1 (argument s).isLt entry.layoutValid.2 entry.recordsRead
      entry.childCounts cursor first.kept.memory regs
  have kept : continuation t = link s :=
    first.kept.registers 30 (by unfold clobbered; decide)
  refine ⟨final, first.trans walked, returned.trans kept, ?_⟩
  rw [value, field_eq]
  rfl

private theorem completed_unique {base link : Address} {s final other : State}
    {trace otherTrace : List Observation}
    (outside : ∀ site : Fin 18, link ≠ sitePC base site)
    (first : Replay base s trace final) (returned : final.pc = link)
    (second : Replay base s otherTrace other) (otherReturned : other.pc = link) :
    trace = otherTrace ∧ final = other := by
  induction first generalizing otherTrace other with
  | done s =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site here => exact False.elim (outside site (returned.symm.trans here))
  | @next s final trace site here live fetched next ih =>
    cases second with
    | done => exact False.elim (outside site (otherReturned.symm.trans here))
    | next otherSite _ _ otherFetched otherTail =>
      have instEq := Option.some.inj (fetched.symm.trans otherFetched)
      have stateEq : (program base).evalInst instructions[site.val]! s =
          (program base).evalInst instructions[otherSite.val]! s :=
        congrArg (fun op => (program base).evalInst op s) instEq
      obtain ⟨traceEq, finalEq⟩ := ih returned (stateEq.symm ▸ otherTail) otherReturned
      exact ⟨by rw [instEq, traceEq], finalEq⟩

private theorem post {s final : State} {layout : Layout} {trace : List Observation}
    (entry : Entry s layout) (execution : Completed s final trace) :
    trace = expectedTrace s layout ∧ final.readReg64 (.gpr 0) = referenceResult s layout ∧
      Preserves s final := by
  obtain ⟨_, expected, returned, result⟩ := witnessed entry
  obtain ⟨traceEq, finalEq⟩ := completed_unique entry.returnOutside execution.1 execution.2
    expected.raw returned
  exact ⟨traceEq, finalEq.symm ▸ result, finalEq.symm ▸ expected.kept⟩

private theorem no_hooks (base pc : Address) : (program base).externAt? pc = none := rfl

private theorem step_deterministic {base : Address} {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  cases first <;> cases second <;> simp_all [no_hooks]

private theorem replay_native {initial s final : State} {layout : Layout} {trace : List Observation}
    (entry : Entry initial layout) (run : Replay initial.pc s trace final) :
    NativePrefix initial trace.length s final := by
  induction run with
  | done => exact .done _
  | next site here live fetch _ ih =>
    exact .step (fun returned => entry.returnOutside site (returned.symm.trans here))
      (.exec live fetch) ih

private theorem prefix_matches {initial s final reached : State} {trace : List Observation} {n : Nat}
    (run : FramedReplay initial.pc s trace final) (returned : final.pc = link initial)
    (running : final.status = .Running) (execution : NativePrefix initial n s reached) :
    n ≤ trace.length ∧ Preserves s reached ∧ reached.status = .Running := by
  induction run generalizing reached n with
  | done =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, .refl _, running⟩
    | step inside => exact False.elim (inside returned)
  | @next s after final event tail step frame _ ih =>
    cases step with
    | next site here live fetched endStep =>
      cases endStep
      cases execution with
      | done => exact ⟨Nat.zero_le _, .refl _, live⟩
      | step _ retired suffix =>
        have eq := step_deterministic (.exec live fetched) retired
        obtain ⟨bound, kept, alive⟩ := ih returned running (eq.symm ▸ suffix)
        exact ⟨Nat.succ_le_succ bound, frame.trans kept, alive⟩

private theorem prefix_info {s reached : State} {layout : Layout} {n : Nat}
    (entry : Entry s layout) (execution : NativePrefix s n s reached) :
    n ≤ bound ∧ Preserves s reached ∧ reached.status = .Running := by
  obtain ⟨_, expected, returned, _⟩ := witnessed entry
  obtain ⟨count, kept, live⟩ := prefix_matches expected returned
    (expected.kept.live.trans entry.live) execution
  exact ⟨Nat.le_trans count (trace_bound entry), kept, live⟩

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

private theorem allowed_read {s : State} {layout : Layout} (entry : Entry s layout)
    (read : Address × Nat) (found : read ∈ (expectedTrace s layout).filterMap Prod.snd) :
    ReadAllowed s layout read := by
  simp only [expectedTrace, startTrace, List.filterMap_append, noReads_empty, List.nil_append,
    List.append_nil, List.filterMap_cons, List.filterMap_nil, List.cons_append, List.mem_cons] at found
  have slotAllowed (j : Nat) (inside : j < layout.records) :
      ReadAllowed s layout (recordAddress (tableBase s) j + 24#64, 8) := by
    refine ⟨entry.recordsRead j inside, rfl, .inr ?_⟩
    intro i within
    simp only [recordAddress, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply region_offset (recordExtent s layout) entry.recordsValid
    change 32 * j + (24 + i) < 32 * layout.records
    omega
  rcases found with context | root | slot
  · subst read
    refine ⟨entry.headerRead, rfl, .inl ?_⟩
    intro i within
    change (headerExtent s).Contains (header s + 8#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact region_offset _ entry.headerValid (8+i) (by change 8+i < 24; omega)
  · subst read
    simpa [recordAddress] using slotAllowed 0 (by unfold Layout.records; omega)
  · obtain ⟨j, inside, rfl⟩ := loopTrace_reads s.pc (tableBase s) layout.childSpans 1
      (argument s).toNat layout.records rfl entry.layoutValid.2 read slot
    exact slotAllowed j inside

private theorem fetch_site {base : Address} {s final : State} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 18, event.1 = sitePC base site := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem allowed_fetch {s final : State} {layout : Layout} {trace : List Observation} (entry : Entry s layout)
    (run : Completed s final trace) (event : Observation) (found : event ∈ trace) :
    s.mem.canExec event.1 4 = true ∧ ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) := by
  obtain ⟨site, address⟩ := fetch_site run.1 found
  rw [address]
  refine ⟨(entry.loaded site).2.1, ?_⟩
  intro i inside
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset (codeExtent s) entry.codeValid
  change 4 * site.val + i < 72
  have := site.isLt
  omega

private theorem traces_agree {a b af bf : State} {la lb : Layout} {x y : List Observation}
    (leftEntry : Entry a la) (rightEntry : Entry b lb) (same : PublicEq a b la lb)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, context, table, index, _, layout⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold expectedTrace startTrace
  rw [ip, context, table, index, layout]

private theorem reference_agrees {a b : State} {la lb : Layout} (same : PublicEq a b la lb) :
    referenceResult a la = referenceResult b lb := by
  obtain ⟨_, _, table, index, _, layout⟩ := same
  rw [referenceResult, referenceResult, table, index, layout]

theorem verified : Expected where
  reference s children _ _ entry run := by
    rw [← ethlib_address_eq]
    exact (post entry run).2.1
  abi _ _ _ _ entry run := by
    have kept := (post entry run).2.2
    have stack := congrArg State.sp kept.ambientEq
    exact ⟨run.2, kept, stack⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found => allowed_fetch entry run event found⟩
    rw [(post entry run).1]
    exact allowed_read entry
  termination _ _ entry := by
    obtain ⟨final, expected, returned, _⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨expected.raw, returned⟩, replay_native entry expected.raw, trace_bound entry⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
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
    have kept := (prefix_info entry run).2.1
    have oracle := congrArg State.oracleIdx kept.ambientEq
    have statusTrace := congrArg State.trace kept.ambientEq
    exact ⟨kept.memory, oracle, statusTrace⟩

end Discv5.Requirements.MsgField.ARM64

namespace ARM64.discv5_msg_field

theorem equal : Discv5.Requirements.MsgField.ARM64.Expected :=
  Discv5.Requirements.MsgField.ARM64.verified

end ARM64.discv5_msg_field
