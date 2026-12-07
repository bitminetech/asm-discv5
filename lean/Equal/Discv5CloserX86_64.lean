import Requirements.Discv5CloserX86_64
import Proofs.Discv5CloserX86_64Replay

namespace Discv5.Requirements.Closer.X86_64

open X86 Discv5.Baseline Discv5.Model.Closer.X86_64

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

private theorem site_bounds : ∀ site : Fin 18,
    0 < (instructionAt site).len ∧ offsets[site.val]! + (instructionAt site).len ≤ 51 := by
  decide +kernel

private theorem fetch_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 18) (i : Nat) (inside : i < (instructionAt site).len) :
    (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      authority.exec (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      canonical (sitePC s.rip site + BitVec.ofNat 64 i) = true := by
  have limit := (site_bounds site).2
  have contained : (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply region_offset _ entry.codeValid
    change offsets[site.val]! + i < 51
    omega
  exact ⟨contained, entry.codeExecutable _ contained⟩

private theorem posted_site {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 18) : canonical (sitePC s.rip site) = true := by
  simpa using (fetch_grant entry site 0 (site_bounds site).1).2.2

private theorem witnessed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ∃ final, FramedReplay s.rip s (callTrace s.rip (left s) (right s) (target s) (stack s) s.mem) final ∧
      Outcome s final (referenceResult s) :=
  replay s entry.loaded entry.live (posted_site entry 15) (posted_site entry 1) entry.returnCanonical

private theorem bounded_loopTrace (base a b t stack : Address) (left right : Nat → BitVec 64) (i n : Nat) :
    (loopTrace base a b t stack left right i n).length ≤ 12 * n + 2 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    by_cases equal : left i = right i
    · simp only [loopTrace, equal, if_true, List.length_append]
      have bound := ih (i + 1)
      change 9 + (3 + (loopTrace base a b t stack left right (i + 1) n).length) ≤ 12 * (n + 1) + 2
      omega
    · simp only [loopTrace, equal, if_false, List.length_append]
      change 9 + 3 ≤ 12 * (n + 1) + 2
      omega

private theorem call_bound (s : Cpu) :
    (callTrace s.rip (left s) (right s) (target s) (stack s) s.mem).length ≤ 51 := by
  have bound := bounded_loopTrace s.rip (left s) (right s) (target s) (stack s)
    (word s.mem (left s)) (word s.mem (right s)) 0 4
  change (loopTrace s.rip (left s) (right s) (target s) (stack s)
    (word s.mem (left s)) (word s.mem (right s)) 0 4).length + 1 ≤ 51
  omega

private theorem match_prefix {base continuation : Address} {s final reached : Cpu}
    {trace other : List Observation} (outside : ∀ site : Fin 18, continuation ≠ sitePC base site)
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
    trace.length ≤ 51 ∧ Preserves s reached ∧ reached.ms = none := by
  obtain ⟨_, actual, result⟩ := witnessed entry
  obtain ⟨bound, frame, _⟩ := match_prefix entry.returnOutside actual result.returned run
  exact ⟨Nat.le_trans bound (call_bound s), frame, frame.live.trans entry.live⟩

private theorem post {authority : Authority} {s final : Cpu} {trace : List Observation}
    (entry : Entry authority s) (run : Completed s final trace) :
    trace = callTrace s.rip (left s) (right s) (target s) (stack s) s.mem ∧
      final.regs.rax = referenceResult s ∧ final.regs.rsp = stack s + 8#64 ∧ Preserves s final := by
  obtain ⟨_, actual, result⟩ := witnessed entry
  obtain ⟨_, frame, doneEq⟩ := match_prefix entry.returnOutside actual result.returned run.1
  obtain ⟨same, finishEq⟩ := doneEq run.2
  exact ⟨same.symm, finishEq ▸ result.result, finishEq ▸ result.stack, frame⟩

private theorem read_shape (base a b target stack : Address) (l r : Nat → BitVec 64)
    (i n : Nat) (remaining : i + n ≤ 4) (read : DataRead)
    (found : read ∈ (loopTrace base a b target stack l r i n).filterMap Prod.snd) :
    read = .returnWord stack ∨
      ∃ j < 4, read = .inputWord (a + offset j) ∨ read = .inputWord (b + offset j) ∨
        read = .inputWord (target + offset j) := by
  induction n generalizing i with
  | zero => exact .inl (by simpa [loopTrace, equalTrace] using found)
  | succ n ih =>
    have inside : i < 4 := by omega
    by_cases equal : l i = r i
    · simp only [loopTrace, equal, if_true, List.filterMap_append] at found
      rcases List.mem_append.mp found with head | tail
      · exact .inr ⟨i, inside, by simpa [scanTrace] using head⟩
      · apply ih (i + 1) (by omega)
        simpa [advanceTrace] using tail
    · simp only [loopTrace, equal, if_false, List.filterMap_append] at found
      rcases List.mem_append.mp found with head | tail
      · exact .inr ⟨i, inside, by simpa [scanTrace] using head⟩
      · exact .inl (by simpa [unequalTrace] using tail)

private theorem input_span (region : Region) (valid : region.Valid) (size : region.size = 32)
    (i : Nat) (inside : i < 4) :
    WordIn region (region.base + offset i) := by
  intro j byte
  unfold offset
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset _ valid
  omega

private theorem allowed_read {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (read : DataRead)
    (found : read ∈ (callTrace s.rip (left s) (right s) (target s) (stack s) s.mem).filterMap Prod.snd) :
    ReadAllowed authority s read := by
  rcases read_shape _ _ _ _ _ _ _ 0 4 (by decide) read found with saved | ⟨j, inside, leftOrRight | leftOrRight | leftOrRight⟩
  · subst read
    have region : WordIn (stackExtent s) (stack s) := by
      intro i byte
      exact region_offset _ entry.stackValid i byte
    exact ⟨rfl, region, fun _ byte => entry.stackRead _ (region _ byte)⟩
  · subst read
    have region := input_span _ entry.leftValid rfl j inside
    exact ⟨.inl region, fun _ byte => entry.leftRead _ (region _ byte)⟩
  · subst read
    have region := input_span _ entry.rightValid rfl j inside
    exact ⟨.inr (.inl region), fun _ byte => entry.rightRead _ (region _ byte)⟩
  · subst read
    have region := input_span _ entry.targetValid rfl j inside
    exact ⟨.inr (.inr region), fun _ byte => entry.targetRead _ (region _ byte)⟩

private theorem fetch_site {base : Address} {s final : Cpu} {trace : List Observation}
    (run : Replay base s trace final) {event : Observation} (found : event ∈ trace) :
    ∃ site : Fin 18, event.1 = sitePC base site := by
  induction run with
  | done => simp at found
  | next site here _ _ _ ih =>
    rcases List.mem_cons.mp found with current | later
    · exact ⟨site, (congrArg Prod.fst current).trans here⟩
    · exact ih later

private theorem congruent_loopTrace (base a b target stack : Address) (l r l' r' : Nat → BitVec 64)
    (i n : Nat) (words : ∀ j, i ≤ j → j < i + n → l j = l' j ∧ r j = r' j) :
    loopTrace base a b target stack l r i n = loopTrace base a b target stack l' r' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨left, right⟩ := words i (by omega) (by omega)
    simp only [loopTrace, left, right, ih (i + 1) (fun j lo hi => words j (by omega) (by omega))]

private theorem traces_agree {authorityA authorityB : Authority} {a b af bf : Cpu} {x y : List Observation}
    (entryA : Entry authorityA a) (entryB : Entry authorityB b) (same : PublicEq a b)
    (first : Completed a af x) (second : Completed b bf y) : x = y := by
  obtain ⟨ip, l, r, t, sp, _, words⟩ := same
  rw [(post entryA first).1, (post entryB second).1]
  unfold callTrace
  rw [← ip, ← l, ← r, ← t, ← sp]
  apply congrArg ((a.rip, none) :: ·)
  apply congruent_loopTrace
  intro i _ inside
  obtain ⟨leftEq, rightEq⟩ := words i (by omega)
  rw [← l] at leftEq
  rw [← r] at rightEq
  exact ⟨leftEq, rightEq⟩

private theorem reference_agrees {a b : Cpu} (same : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨⟨_, _, _, _, _, _, words⟩, targetWords⟩ := same
  unfold referenceResult
  rw [Reference.Closer.compare_words, Reference.Closer.compare_words]
  apply Reference.Closer.scan_congr
  intro i _ inside
  exact ⟨(words i (by omega)).1, (words i (by omega)).2, targetWords i (by omega)⟩

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.1
  abi _ _ _ _ entry run := by
    obtain ⟨_, _, stack, frame⟩ := post entry run
    exact ⟨run.2, frame, stack⟩
  memorySafety _ _ entry := by
    refine ⟨fun _ _ execution => (prefix_info entry execution).2, ?_⟩
    intro _ _ run
    refine ⟨?_, ?_⟩
    · rw [(post entry run).1]
      exact allowed_read entry
    · intro event found
      obtain ⟨site, address⟩ := fetch_site run.1 found
      refine ⟨site, address, ?_⟩
      rw [address]
      exact fetch_grant entry site
  termination _ s entry := by
    obtain ⟨final, actual, result⟩ := witnessed entry
    exact ⟨⟨final, _, ⟨actual.raw, result.returned⟩, call_bound s⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ _ _ entryA entryB same runA runB := by
    obtain ⟨_, a, _, fa⟩ := post entryA runA
    obtain ⟨_, b, _, fb⟩ := post entryB runB
    exact ⟨fa.memory, fb.memory, a.trans ((reference_agrees same).trans b.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ entryA entryB same runA runB := by
    obtain ⟨_, a, _, fa⟩ := post entryA runA
    obtain ⟨_, b, _, fb⟩ := post entryB runB
    exact ⟨traces_agree entryA entryB same.1 runA runB, fa.memory, fb.memory,
      a.trans (same.2.trans b.symm)⟩
  timing := ⟨by decide +kernel, fun model _ _ _ _ _ _ _ _ entryA entryB same runA runB =>
    congrArg (timingCost model) (traces_agree entryA entryB same runA runB)⟩
  effects _ _ _ _ entry run := (prefix_info entry run).2.1

end Discv5.Requirements.Closer.X86_64

namespace X86_64.discv5_closer

theorem equal : Discv5.Requirements.Closer.X86_64.Expected :=
  Discv5.Requirements.Closer.X86_64.verified

end X86_64.discv5_closer
