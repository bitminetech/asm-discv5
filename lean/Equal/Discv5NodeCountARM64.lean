import Requirements.Discv5NodeCountARM64
import Proofs.Discv5NodeCountARM64Trace

namespace Discv5.Requirements.NodeCount.ARM64

set_option maxRecDepth 4000

open Arm64 Discv5.Baseline Discv5.Model.NodeCount.ARM64 Discv5.Reference.NodeCount

private def expectedTrace (s : State) : List Observation :=
  startTrace s ++ scanTrace s.pc (tableBase s) (slotAt s.mem (tableBase s))
    (bucket s) (kind s) 0 slots ++ noReads s.pc [26, 27, 28]

private theorem trace_bound (s : State) : (expectedTrace s).length ≤ bound := by
  have scan := scanTrace_bound s.pc (tableBase s) (slotAt s.mem (tableBase s))
    (bucket s) (kind s) 0 slots
  simp only [expectedTrace, List.length_append, startTrace, noReads, List.length_map,
    List.length_cons, List.length_nil]
  unfold bound
  omega

private theorem slot_nonzero {s : State} (entry : Entry s) (i : Nat) (inside : i < slots) :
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

private theorem witnessed {s : State} (entry : Entry s) :
    ∃ final, FramedReplay s.pc s (expectedTrace s) final ∧
      final.pc = continuation s ∧ returnValues final = referenceResult s := by
  have start : Cursor s.pc 0 s := ⟨entry.loaded, (BitVec.add_zero _).symm, entry.live⟩
  obtain ⟨p, introRun, introCursor, introRegs⟩ := prologue start entry.scratchRead
  have lease : TableLease s.mem (tableBase s) :=
    ⟨entry.markerRead, entry.bucketRead, entry.addedRead, slot_nonzero entry⟩
  obtain ⟨q, scan, scanCursor, scanRegs⟩ :=
    scan_to_end (memory := s.mem) 0 slots rfl introCursor introRun.kept.memory lease introRegs
  obtain ⟨final, endRun, returned, tally, free, oldest⟩ := epilogue scanCursor scanRegs
  have kept := introRun.kept.trans scan.kept
  have link : q.readReg64 (.gpr 30) = continuation s := by
    have r := kept.registers 30 (by unfold clobbered; decide)
    exact r
  refine ⟨final, (introRun.trans scan).trans endRun, returned.trans link, ?_⟩
  unfold returnValues referenceResult
  dsimp only
  rw [tally, free, oldest]
  rfl

private theorem completed_unique {base link : Address} {s final other : State}
    {trace otherTrace : List Observation}
    (outside : ∀ site : Fin 29, link ≠ sitePC base site)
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

private theorem post {s final : State} {trace : List Observation} (entry : Entry s)
    (execution : Completed s final trace) :
    trace = expectedTrace s ∧ returnValues final = referenceResult s ∧ Preserves s final := by
  obtain ⟨_, expected, returned, result⟩ := witnessed entry
  obtain ⟨traceEq, finalEq⟩ := completed_unique entry.returnOutside execution.1 execution.2
    expected.raw returned
  exact ⟨traceEq, finalEq.symm ▸ result, finalEq.symm ▸ expected.kept⟩

private theorem no_hooks (base pc : Address) : (program base).externAt? pc = none := rfl

private theorem step_deterministic {base : Address} {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  cases first <;> cases second <;> simp_all [no_hooks]

private theorem replay_native {initial s final : State} {trace : List Observation}
    (entry : Entry initial) (run : Replay initial.pc s trace final) :
    NativePrefix initial trace.length s final := by
  induction run with
  | done => exact .done _
  | next site here live fetch _ ih =>
    exact .step (fun returned => entry.returnOutside site (returned.symm.trans here))
      (.exec live fetch) ih

private theorem prefix_matches {initial s final reached : State} {trace : List Observation} {n : Nat}
    (run : FramedReplay initial.pc s trace final) (returned : final.pc = continuation initial)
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

private theorem prefix_info {s reached : State} {n : Nat}
    (entry : Entry s) (execution : NativePrefix s n s reached) :
    n ≤ bound ∧ Preserves s reached ∧ reached.status = .Running := by
  obtain ⟨_, expected, returned, _⟩ := witnessed entry
  obtain ⟨count, kept, live⟩ := prefix_matches expected returned
    (expected.kept.live.trans entry.live) execution
  exact ⟨Nat.le_trans count (trace_bound s), kept, live⟩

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

private theorem allowed_read {s : State} (entry : Entry s) (read : Address × Nat)
    (found : read ∈ (expectedTrace s).filterMap Prod.snd) : ReadAllowed s read := by
  simp only [expectedTrace, List.filterMap_append, List.append_nil, startTrace,
    List.filterMap_cons, noReads_empty, List.mem_append, List.mem_singleton] at found
  rcases found with context | table
  · subst read
    refine ⟨entry.scratchRead, .inr rfl, .inl ?_⟩
    intro i inside
    change (scratchExtent s).Contains (scratch s + 8#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact region_offset _ entry.scratchValid (8 + i) (by change 8 + i < 16; omega)
  · obtain ⟨i, inside, marker | label | timestamp⟩ :=
      scanTrace_reads s.pc (tableBase s) (slotAt s.mem (tableBase s))
        (bucket s) (kind s) 0 slots (by simp) read table
    all_goals
      subst read
      refine ⟨?_, ?_, .inr ?_⟩
      · first | exact entry.markerRead i inside | exact entry.bucketRead i inside |
          exact entry.addedRead i inside
      · first | exact .inl rfl | exact .inr rfl
      · intro j width
        have within : i < 442 := inside
        simp only [slotAddress, slotSize, BitVec.add_assoc]
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
        apply region_offset (tableExtent s) entry.tableValid
        change _ < 442 * 448
        omega

private theorem fetch_site {base : Address} {s final : State} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 29, event.1 = sitePC base site := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem allowed_fetch {s final : State} {trace : List Observation} (entry : Entry s)
    (run : Completed s final trace) (event : Observation) (found : event ∈ trace) :
    s.mem.canExec event.1 4 = true ∧ ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) := by
  obtain ⟨site, address⟩ := fetch_site run.1 found
  rw [address]
  refine ⟨(entry.loaded site).2.1, ?_⟩
  intro i inside
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset (codeExtent s) entry.codeValid
  change 4 * site.val + i < 116
  have := site.isLt
  omega

private theorem traces_agree {a b af bf : State} {x y : List Observation}
    (leftEntry : Entry a) (rightEntry : Entry b) (same : PublicEq a b)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, context, table, bkt, filter, _, words⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold expectedTrace startTrace scratchRead
  change ((sitePC a.pc 0, some (scratch a + 8#64, 8)) :: _) ++ _ ++ _ =
    ((sitePC b.pc 0, some (scratch b + 8#64, 8)) :: _) ++ _ ++ _
  rw [← ip, ← context, ← table, ← bkt, ← filter]
  have agree : ∀ i < slots, slotAt a.mem (tableBase a) i = slotAt b.mem (tableBase a) i := by
    intro i inside
    exact (words i inside).trans (congrArg (fun t => slotAt b.mem t i) table.symm)
  have scanEq := scanTrace_congr (base := a.pc) (table := tableBase a)
    (bucket := bucket a) (kind := kind a) 0 slots (Nat.le_refl slots) agree
  exact congrArg (fun trace => ((sitePC a.pc 0, some (scratch a + 8#64, 8)) ::
    noReads a.pc [1, 2, 3, 4, 5]) ++ trace ++ noReads a.pc [26, 27, 28]) scanEq

private theorem reference_agrees {a b : State} (same : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨_, _, table, bkt, filter, _, words⟩ := same
  have result := scanSlots_congr (bucket := bucket a) (kind := kind a) (n := slots) words
  change count (slotAt a.mem (tableBase a)) (bucket a) (kind a) =
    count (slotAt b.mem (tableBase b)) (bucket a) (kind a) at result
  unfold referenceResult
  dsimp only
  rw [← bkt, ← filter, result, table]

theorem verified : Expected where
  reference _ _ _ entry run := (post entry run).2.1
  abi _ _ _ entry run := by
    have kept := (post entry run).2.2
    have stack := congrArg State.sp kept.ambientEq
    exact ⟨run.2, kept, stack⟩
  memorySafety _ entry := by
    refine ⟨fun _ _ execution => (prefix_info entry execution).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found => allowed_fetch entry run event found⟩
    rw [(post entry run).1]
    exact allowed_read entry
  termination _ entry := by
    obtain ⟨final, expected, returned, _⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨expected.raw, returned⟩, replay_native entry expected.raw, trace_bound _⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traces_agree aEntry bEntry same aRun bRun, ar.trans ((reference_agrees same).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨traces_agree aEntry bEntry same.1 aRun bRun, af.memory, bf.memory,
      ar.trans (same.2.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model) (traces_agree aEntry bEntry same aRun bRun)⟩
  effects _ _ _ entry execution := by
    have kept := (prefix_info entry execution).2.1
    have oracle := congrArg State.oracleIdx kept.ambientEq
    have trace := congrArg State.trace kept.ambientEq
    exact ⟨kept.memory, oracle, trace⟩

end Discv5.Requirements.NodeCount.ARM64

namespace ARM64.discv5_node_count

theorem equal : Discv5.Requirements.NodeCount.ARM64.Expected :=
  Discv5.Requirements.NodeCount.ARM64.verified

end ARM64.discv5_node_count
