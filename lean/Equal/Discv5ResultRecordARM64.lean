import Requirements.Discv5ResultRecordARM64
import Proofs.Discv5ResultRecordARM64Run

namespace Discv5.Requirements.ResultRecord.ARM64

set_option maxRecDepth 4000

open Arm64 Discv5.Baseline Discv5.Model.ResultRecord.ARM64 Discv5.Reference.ResultRecord

private theorem trace_bound (s : State) : (callTrace s).length ≤ bound := by
  unfold callTrace
  split <;> simp [bound]

private theorem witnessed {s : State} (entry : Entry s) :
    ∃ final, FramedReplay s.pc s (callTrace s) final ∧
      final.pc = link s ∧ returnPair final = outcome s :=
  call_run ⟨entry.loaded, (BitVec.add_zero _).symm, entry.live⟩ entry.localRead entry.slotRead

private theorem completed_unique {base link : Address} {s final other : State}
    {trace otherTrace : List Observation}
    (outside : ∀ site : Fin 8, link ≠ sitePC base site)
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

private theorem post {s final : State} {trace : List Observation}
    (entry : Entry s) (execution : Completed s final trace) :
    trace = callTrace s ∧ returnPair final = outcome s ∧
      Preserves s final := by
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

private theorem offset_span (region : Region) (valid : region.Valid) (offset width : Nat)
    (bound : offset + width ≤ region.size) :
    ∀ i < width, region.Contains (region.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  intro i inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset region valid _ (by omega)

private theorem allowed_read {s : State} (entry : Entry s)
    (read : Address × Nat) (found : read ∈ (callTrace s).filterMap Prod.snd) :
    ReadAllowed s read := by
  by_cases localRecord : selected s = 0#64
  · have observed : read = (scratch s + 8#64, 8) ∨ read = (stateBase s + 184#64, 8) := by
      simpa [callTrace, localRecord, List.filterMap_cons] using found
    obtain ⟨context, state⟩ := entry.localValid localRecord
    obtain ⟨ctxRead, stateRead⟩ := entry.localRead localRecord
    rcases observed with rfl | rfl
    · refine ⟨rfl, ctxRead, ?_⟩
      intro i inside
      rw [if_pos localRecord]
      exact .inl (offset_span (contextExtent s) context 8 8 (by change 16 ≤ 16; decide) i inside)
    · refine ⟨rfl, stateRead, ?_⟩
      intro i inside
      rw [if_pos localRecord]
      exact .inr (offset_span (stateExtent s) state 184 8 (by change 192 ≤ 492; decide) i inside)
  · have observed : read = (selected s + 136#64, 8) := by
      simpa [callTrace, localRecord, List.filterMap_cons] using found
    subst read
    refine ⟨rfl, entry.slotRead localRecord, ?_⟩
    intro i inside
    rw [if_neg localRecord]
    exact offset_span (slotExtent s) (entry.slotValid localRecord) 136 8 (by change 144 ≤ 448; decide) i inside

private theorem result_borrow {s : State} (entry : Entry s) : ResultBorrow s (outcome s) := by
  by_cases localRecord : selected s = 0#64
  · have fits := entry.localLength localRecord
    have value : outcome s = (stateBase s + 192#64, s.mem.read64 (stateBase s + 184#64)) := by
      simp [outcome, access, localRecord, stateBase, statePointerOffset, localLengthOffset, localRecordOffset]
    rw [value]
    refine ⟨fits, ?_⟩
    intro i inside
    have bound : i < capacity := Nat.lt_of_lt_of_le inside fits
    rw [if_pos localRecord]
    exact ⟨entry.localBytes localRecord i bound,
      offset_span (stateExtent s) (entry.localValid localRecord).2 192 capacity (by change 492 ≤ 492; decide) i bound⟩
  · have fits := entry.slotLength localRecord
    have value : outcome s = (selected s + 144#64, s.mem.read64 (selected s + 136#64)) := by
      simp [outcome, access, localRecord, slotLengthOffset, slotRecordOffset]
    rw [value]
    refine ⟨fits, ?_⟩
    intro i inside
    have bound : i < capacity := Nat.lt_of_lt_of_le inside fits
    rw [if_neg localRecord]
    exact ⟨entry.slotBytes localRecord i bound,
      offset_span (slotExtent s) (entry.slotValid localRecord) 144 capacity (by change 444 ≤ 448; decide) i bound⟩

private theorem fetch_site {base : Address} {s final : State} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 8, event.1 = sitePC base site := by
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
  change 4 * site.val + i < 32
  have := site.isLt
  omega

private theorem traces_agree {a b : State} (same : PublicEq a b) : callTrace a = callTrace b := by
  obtain ⟨ip, selector, _, bases⟩ := same
  by_cases localRecord : selected a = 0#64
  · have localB := selector.symm.trans localRecord
    obtain ⟨ctx, state⟩ := bases localRecord
    simp only [callTrace, localRecord, localB, if_true, ip, ctx, state]
  · have nonlocalB : selected b ≠ 0#64 := fun h => localRecord (selector.trans h)
    simp only [callTrace, nonlocalB, if_false, ip, selector]

private theorem outputs_agree {a b : State} (same : LeaseAgreement a b) : outcome a = outcome b := by
  obtain ⟨⟨_, selector, _, bases⟩, localLen, slotLen⟩ := same
  by_cases localRecord : selected a = 0#64
  · have localB := selector.symm.trans localRecord
    obtain ⟨_, state⟩ := bases localRecord
    change (if selected a = 0#64 then
      (stateBase a + 192#64, a.mem.read64 (stateBase a + 184#64)) else _) =
      (if selected b = 0#64 then
      (stateBase b + 192#64, b.mem.read64 (stateBase b + 184#64)) else _)
    rw [if_pos localRecord, if_pos localB, localLen localRecord, state]
  · have nonlocalB : selected b ≠ 0#64 := fun h => localRecord (selector.trans h)
    change (if selected a = 0#64 then _ else
      (selected a + 144#64, a.mem.read64 (selected a + 136#64))) =
      (if selected b = 0#64 then _ else
      (selected b + 144#64, b.mem.read64 (selected b + 136#64)))
    rw [if_neg localRecord, if_neg nonlocalB, slotLen localRecord, selector]

theorem verified : Expected where
  reference _ _ _ entry run := (post entry run).2.1
  abi _ _ _ entry run := by
    have kept := (post entry run).2.2
    have stack := congrArg State.sp kept.ambientEq
    exact ⟨run.2, kept, stack⟩
  memorySafety _ entry := by
    refine ⟨fun _ _ run => (prefix_info entry run).2, ?_⟩
    intro _ _ run
    refine ⟨?_, fun event found => allowed_fetch entry run event found, ?_⟩
    · rw [(post entry run).1]
      exact allowed_read entry
    · rw [(post entry run).2.1]
      exact result_borrow entry
  termination _ entry := by
    obtain ⟨final, expected, returned, _⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨expected.raw, returned⟩, replay_native entry expected.raw, trace_bound _⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨traceA, ar, af⟩ := post aEntry aRun
    obtain ⟨bt, br, bf⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, traceA.trans ((traces_agree same.1).trans bt.symm),
      ar.trans ((outputs_agree same).trans br.symm)⟩
  publicTrace _ _ _ _ _ _ aEntry bEntry same aRun bRun :=
    (post aEntry aRun).1.trans ((traces_agree same).trans (post bEntry bRun).1.symm)
  disclosure _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨traceA, ar, af⟩ := post aEntry aRun
    obtain ⟨bt, br, bf⟩ := post bEntry bRun
    exact ⟨traceA.trans ((traces_agree same.1).trans bt.symm), af.memory, bf.memory,
      ar.trans (same.2.trans br.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ aEntry bEntry same aRun bRun =>
    congrArg (timingCost model)
      ((post aEntry aRun).1.trans ((traces_agree same).trans (post bEntry bRun).1.symm))⟩
  effects _ _ _ entry run := by
    have kept := (prefix_info entry run).2.1
    have oracle := congrArg State.oracleIdx kept.ambientEq
    have trace := congrArg State.trace kept.ambientEq
    exact ⟨kept.memory, oracle, trace⟩

end Discv5.Requirements.ResultRecord.ARM64

namespace ARM64.discv5_result_record

theorem equal : Discv5.Requirements.ResultRecord.ARM64.Expected :=
  Discv5.Requirements.ResultRecord.ARM64.verified

end ARM64.discv5_result_record
