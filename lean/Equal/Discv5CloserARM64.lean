import Requirements.Discv5CloserARM64
import Proofs.Discv5CloserARM64Replay

namespace Discv5.Requirements.Closer.ARM64

open Arm64 Discv5.Baseline Discv5.Model.Closer.ARM64

private theorem witnessed {s : State} (entry : Entry s) :
    ∃ final, FramedReplay s.pc s (callTrace s.pc (left s) (right s) (target s) s.mem) final ∧
      final.pc = continuation s ∧ final.readReg64 (.gpr 0) = referenceResult s :=
  replay s entry.loaded entry.live entry.leftRead entry.rightRead entry.targetRead

private theorem completed_unique {base link : Address} {s final other : State}
    {trace otherTrace : List Observation}
    (outside : ∀ site : Fin 17, link ≠ sitePC base site)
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
    trace = callTrace s.pc (left s) (right s) (target s) s.mem ∧
      final.readReg64 (.gpr 0) = referenceResult s ∧ Preserves s final := by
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
    n ≤ 51 ∧ Preserves s reached ∧ reached.status = .Running := by
  obtain ⟨_, expected, returned, _⟩ := witnessed entry
  obtain ⟨count, kept, live⟩ := prefix_matches expected returned
    (expected.kept.live.trans entry.live) execution
  exact ⟨Nat.le_trans count (callTrace_bound _ _ _ _ _), kept, live⟩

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

private theorem read_span (r : Region) (size : r.size = 32) (valid : r.Valid)
    (j : Nat) (within : j < 4) :
    ∀ i < 8, r.Contains (r.base + offset j + BitVec.ofNat 64 i) := by
  intro i inside
  unfold offset
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset r valid
  omega

private theorem allowed_read {s : State} (entry : Entry s) (read : Address × Nat)
    (found : read ∈ (callTrace s.pc (left s) (right s) (target s) s.mem).filterMap Prod.snd) :
    ReadAllowed s read := by
  obtain ⟨i, within, chosen | chosen | chosen⟩ := callTrace_reads _ _ _ _ _ read found
  · subst read
    exact ⟨rfl, entry.leftRead i within, .inl (read_span _ rfl entry.leftValid i within)⟩
  · subst read
    exact ⟨rfl, entry.rightRead i within, .inr (.inl (read_span _ rfl entry.rightValid i within))⟩
  · subst read
    exact ⟨rfl, entry.targetRead i within, .inr (.inr (read_span _ rfl entry.targetValid i within))⟩

private theorem fetch_site {base : Address} {s final : State} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 17, event.1 = sitePC base site := by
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
  change 4 * site.val + i < 68
  have := site.isLt
  omega

private theorem traces_agree {a b af bf : State} {x y : List Observation}
    (leftEntry : Entry a) (rightEntry : Entry b) (same : PublicEq a b)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, l, r, t, _, publicWords⟩ := same
  rw [(post leftEntry first).1, (post rightEntry second).1]
  unfold callTrace
  rw [← ip, ← l, ← r, ← t]
  apply congrArg ((a.pc, none) :: ·)
  apply loopTrace_congr
  intro i _ inside
  obtain ⟨leftEq, rightEq⟩ := publicWords i (by omega)
  rw [← l] at leftEq
  rw [← r] at rightEq
  exact ⟨leftEq, rightEq⟩

private theorem reference_agrees {a b : State} (same : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨⟨_, _, _, _, _, publicWords⟩, targetWords⟩ := same
  unfold referenceResult
  rw [Reference.Closer.compare_words, Reference.Closer.compare_words]
  apply Reference.Closer.scan_congr
  intro i _ inside
  exact ⟨(publicWords i (by omega)).1, (publicWords i (by omega)).2, targetWords i (by omega)⟩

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
    exact ⟨⟨final, _, ⟨expected.raw, returned⟩, replay_native entry expected.raw, callTrace_bound _ _ _ _ _⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ aEntry bEntry same aRun bRun := by
    obtain ⟨_, ar, af⟩ := post aEntry aRun
    obtain ⟨_, br, bf⟩ := post bEntry bRun
    exact ⟨af.memory, bf.memory, ar.trans ((reference_agrees same).trans br.symm)⟩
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

end Discv5.Requirements.Closer.ARM64

namespace ARM64.discv5_closer

theorem equal : Discv5.Requirements.Closer.ARM64.Expected :=
  Discv5.Requirements.Closer.ARM64.verified

end ARM64.discv5_closer
