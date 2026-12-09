import Proofs.Discv5CandidateInsertX86_64GrantsLocal

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem scanOrderGranted {a : Authority} {initial s : Cpu} {i fuel : Nat}
    (entry : Entry a initial) (start : ScanState initial s 24 i) (remaining : i + fuel = count initial) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      ScanState initial t 35 (remainingPosition initial i fuel) ∧
      ∀ e ∈ trace, EventGranted a initial e := by
  induction fuel generalizing i s with
  | zero =>
    obtain ⟨t, guard, done⟩ := scanGuard entry start (by omega)
    have exhausted : ¬i < count initial := by omega
    rw [if_neg exhausted] at done
    exact ⟨t, _, NativeTrace.ofReplay guard, by simpa [remainingPosition, List.range'] using done,
      (plain_traces_granted entry).2.2.2.1⟩
  | succ fuel ih =>
    have inside : i < count initial := by omega
    obtain ⟨u, guard, afterGuard⟩ := scanGuard entry start (by omega)
    rw [if_pos inside] at afterGuard
    obtain ⟨v, setup, ready⟩ := closerSetup entry inside afterGuard
    obtain ⟨call, _, _, _⟩ := enter_closer entry ready
    obtain ⟨w, ctrace, closer, returned, _, events, shape, complete⟩ := closerPost entry inside ready
    have childSafe : ∀ e ∈ ctrace, EventGranted a initial e := by
      rw [shape]
      exact closer_trace_granted entry inside ready complete
    obtain ⟨x, branch, branched⟩ := closerBranch entry returned
    have decision := nearer_test returned
    rw [decision] at branched
    cases hit : nearerAt initial i with
    | true =>
      simp only [hit, if_true] at branched
      refine ⟨x, _, (NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append
        ((NativeTrace.ofReplay call).append (closer.append (NativeTrace.ofReplay branch)))), ?_, ?_⟩
      · simpa [remainingPosition, List.range'_succ, hit] using branched
      · intro e member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with guardMem | setupMem | callMem | childMem | branchMem
        · exact (plain_traces_granted entry).2.2.2.1 e guardMem
        · exact (plain_traces_granted entry).2.2.2.2.1 e setupMem
        · subst e; exact call_event_granted entry 30 (by decide +kernel)
        · exact childSafe e childMem
        · exact (plain_traces_granted entry).2.2.2.2.2.1 e branchMem
    | false =>
      simp only [hit, Bool.false_eq_true, if_false] at branched
      obtain ⟨y, advance, next⟩ := scanAdvance entry branched
      obtain ⟨z, tail, later, done, tailSafe⟩ := ih next (by omega)
      have idx : remainingPosition initial i (fuel + 1) = remainingPosition initial (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, hit]
        omega
      refine ⟨z, _, (NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append
        ((NativeTrace.ofReplay call).append (closer.append ((NativeTrace.ofReplay branch).append
          ((NativeTrace.ofReplay advance).append later))))), idx.symm ▸ done, ?_⟩
      intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with guardMem | setupMem | callMem | childMem | branchMem | advanceMem | tailMem
      · exact (plain_traces_granted entry).2.2.2.1 e guardMem
      · exact (plain_traces_granted entry).2.2.2.2.1 e setupMem
      · subst e; exact call_event_granted entry 30 (by decide +kernel)
      · exact childSafe e childMem
      · exact (plain_traces_granted entry).2.2.2.2.2.1 e branchMem
      · exact (plain_traces_granted entry).2.2.2.2.2.2.1 e advanceMem
      · exact tailSafe e tailMem

theorem scanFromEntryGranted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ScanState initial t 35 (position (identifier initial.mem (lookup initial))
        (readNode initial.mem (node initial)) (active initial initial)) ∧ ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨eq, sites, callee, post, _, complete⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have unmatched : EqualBranched initial b false := by simpa [different] using split
  obtain ⟨f, setupFind, findReady⟩ := findSetup entry unmatched
  obtain ⟨findCall, _, _, _⟩ := enter_find entry findReady
  obtain ⟨q, findTrace, findNative, findPostState, _, findComplete⟩ := findPost entry findReady
  have zero : q.regs.rax = 0#64 := by rw [findPostState.value, findReference entry findReady, absent]
  obtain ⟨v, findBranchRun, found⟩ := findBranch entry findPostState
  have noMatch : FindBranched initial v false := by simpa [zero] using found
  obtain ⟨w, startRun, scan⟩ := scanStart entry noMatch
  obtain ⟨t, scanTrace, order, result, scanSafe⟩ := scanOrderGranted entry scan (i := 0) (fuel := count initial) (by omega)
  rw [position_model] at result
  refine ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
    (NativeTrace.ofReplay call)).append callee).append
      ((NativeTrace.ofReplay (branch.append setupFind)).append ((NativeTrace.ofReplay findCall).append
        (findNative.append ((NativeTrace.ofReplay (findBranchRun.append startRun)).append order)))), result, ?_⟩
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with (((prepMem | setupMem) | callMem) | equalMem) |
    ((branchMem | setupFindMem) | findCallMem | findMem | (findBranchMem | startMem) | scanMem)
  · exact prepare_trace_granted entry e prepMem
  · exact equal_setup_granted entry e setupMem
  · subst e; exact call_event_granted entry 14 (by decide +kernel)
  · exact equal_trace_granted entry ready complete e equalMem
  · exact (plain_traces_granted entry).1 e branchMem
  · exact (plain_traces_granted entry).2.1 e setupFindMem
  · subst e; exact call_event_granted entry 19 (by decide +kernel)
  · exact find_trace_granted entry findReady findComplete e findMem
  · exact (plain_traces_granted entry).2.2.1 e findBranchMem
  · exact scan_start_granted entry e startMem
  · exact scanSafe e scanMem

theorem full_trace_granted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64)
    (full : capacity ≤ position (identifier initial.mem (lookup initial))
      (readNode initial.mem (node initial)) (active initial initial)) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨u, first, native, scan, safe⟩ := scanFromEntryGranted entry different absent
  obtain ⟨v, guard, edge⟩ := capacityGuard entry scan (position_limit entry)
  have noRoom : ¬position (identifier initial.mem (lookup initial))
      (readNode initial.mem (node initial)) (active initial initial) < capacity := by omega
  rw [if_neg noRoom] at edge
  obtain ⟨t, tail, abi, _, _, _⟩ := reject entry
    ⟨edge.cursor, edge.stackPtr, edge.scratchReg, edge.lookupReg, edge.nodeReg⟩
  refine ⟨t, _, native.append ((NativeTrace.ofReplay guard).append tail), abi.1, ?_⟩
  intro e member
  simp only [List.mem_append] at member
  rcases member with firstMem | guardMem | tailMem
  · exact safe e firstMem
  · exact (plain_traces_granted entry).2.2.2.2.2.2.2.1 e guardMem
  · exact reject_trace_granted entry e tailMem

end Discv5.CandidateInsert.X86_64
