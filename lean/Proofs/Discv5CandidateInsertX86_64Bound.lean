import Proofs.Discv5CandidateInsertX86_64Universal

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem scanFromEntryBounded {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ScanState initial t 35 (position (identifier initial.mem (lookup initial))
        (readNode initial.mem (node initial)) (active initial initial)) ∧ trace.length ≤ 7000 := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨e, eqSites, callee, post, eqBound, _⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have unmatched : EqualBranched initial b false := by simpa [different] using split
  obtain ⟨f, setupFind, findReady⟩ := findSetup entry unmatched
  obtain ⟨findCall, _, _, _⟩ := enter_find entry findReady
  obtain ⟨q, findTrace, findNative, findPostState, findBound, _⟩ := findPost entry findReady
  have zero : q.regs.rax = 0#64 := by
    rw [findPostState.value, findReference entry findReady, absent]
  obtain ⟨v, findBranchRun, found⟩ := findBranch entry findPostState
  have noMatch : FindBranched initial v false := by simpa [zero] using found
  obtain ⟨w, startRun, scan⟩ := scanStart entry noMatch
  obtain ⟨t, scanTrace, order, result, scanBound⟩ := scanOrder entry scan (i := 0) (fuel := count initial) (by omega)
  rw [position_model] at result
  refine ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
    (NativeTrace.ofReplay call)).append callee).append
      ((NativeTrace.ofReplay (branch.append setupFind)).append ((NativeTrace.ofReplay findCall).append
        (findNative.append ((NativeTrace.ofReplay (findBranchRun.append startRun)).append order)))), result, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, blend_length, prepareTrace, prologueTrace, equalSetupTrace,
    equalBranchTrace, findSetupTrace, findBranchTrace, scanStartTrace] at *
  have limit := entry.countLimit
  unfold Discv5.CandidateFind.X86_64.bound capacity Discv5.Reference.CandidateFind.capacity at *
  omega

theorem bounded_completion {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ trace.length ≤ 10000 := by
  by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)
  · obtain ⟨p, prep, args⟩ := prepare entry
    obtain ⟨c, setup, ready⟩ := equalSetup entry args
    obtain ⟨call, _, _, _⟩ := enter_equal entry ready
    obtain ⟨e, eqSites, callee, post, eqBound, _⟩ := equalPost entry ready
    obtain ⟨b, branch, split⟩ := equalBranch entry post
    have matched : EqualBranched initial b true := by simpa [same] using split
    obtain ⟨t, tail, abi, _, _, _⟩ := reject entry matched
    refine ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
      (NativeTrace.ofReplay call)).append callee).append ((NativeTrace.ofReplay branch).append tail), abi.1, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, blend_length, prepareTrace,
      prologueTrace, equalSetupTrace, equalBranchTrace, rejectTrace, finishTrace, popTrace] at *
    omega
  · by_cases present : candidateResult initial ≠ 0#64
    · obtain ⟨p, prep, args⟩ := prepare entry
      obtain ⟨c, setup, ready⟩ := equalSetup entry args
      obtain ⟨call, _, _, _⟩ := enter_equal entry ready
      obtain ⟨e, eqSites, callee, post, eqBound, _⟩ := equalPost entry ready
      obtain ⟨b, branch, split⟩ := equalBranch entry post
      have unmatched : EqualBranched initial b false := by simpa [same] using split
      obtain ⟨f, setupFind, findReady⟩ := findSetup entry unmatched
      obtain ⟨findCall, _, _, _⟩ := enter_find entry findReady
      obtain ⟨q, findTrace, findNative, findPostState, findBound, _⟩ := findPost entry findReady
      have nonzero : q.regs.rax ≠ 0#64 := by
        rw [findPostState.value, findReference entry findReady]
        exact present
      obtain ⟨v, findBranchRun, found⟩ := findBranch entry findPostState
      have flag : (q.regs.rax != 0#64) = true := by
        simp only [bne_iff_ne]
        exact nonzero
      have matched : FindBranched initial v true := by rw [← flag]; exact found
      obtain ⟨t, tail, abi, _, _, _⟩ := findRejected entry matched
      refine ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
        (NativeTrace.ofReplay call)).append callee).append
          ((NativeTrace.ofReplay (branch.append setupFind)).append ((NativeTrace.ofReplay findCall).append
            (findNative.append ((NativeTrace.ofReplay findBranchRun).append tail)))), abi.1, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil, blend_length, prepareTrace,
        prologueTrace, equalSetupTrace, equalBranchTrace, findSetupTrace, findBranchTrace,
        rejectTrace, finishTrace, popTrace] at *
      unfold Discv5.CandidateFind.X86_64.bound Discv5.Reference.CandidateFind.capacity at *
      omega
    · have absent : candidateResult initial = 0#64 := by simpa using present
      obtain ⟨scanned, firstTrace, first, scan, bound⟩ := scanFromEntryBounded entry same absent
      have scan' : ScanState initial scanned 35 (insertionIndex initial) := scan
      obtain ⟨guarded, guard, edge⟩ := capacityGuard entry scan' (position_limit entry)
      by_cases inside : insertionIndex initial < capacity
      · have countBound : insertionIndex initial ≤ count initial := by
          have h := position_bound (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial initial)
          simpa [insertionIndex, active, count] using h
        have ordered : insertionIndex initial ≤ lastSlot initial := by
          unfold lastSlot
          apply Nat.le_min.mpr
          constructor
          · exact countBound
          · change insertionIndex initial < 16 at inside
            change insertionIndex initial ≤ 15
            omega
        rw [if_pos inside] at edge
        obtain ⟨shifted, setup, ready⟩ := shiftSetup entry edge
        obtain ⟨t, tail, run, abi, _, _, _, _, _, length⟩ := insertOutcome entry ready inside ordered
        refine ⟨t, _, first.append ((NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append run)), abi.1, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil, capacityTrace, shiftSetupTrace] at *
        split <;> simp_all only [List.length_cons, List.length_nil]
        all_goals unfold lastSlot capacity Discv5.Reference.CandidateFind.capacity at *
        all_goals have limit := Nat.min_le_right (count initial) 15
        all_goals omega
      · rw [if_neg inside] at edge
        obtain ⟨t, tail, abi, _, _, _⟩ := reject entry
          ⟨edge.cursor, edge.stackPtr, edge.scratchReg, edge.lookupReg, edge.nodeReg⟩
        refine ⟨t, _, first.append ((NativeTrace.ofReplay guard).append tail), abi.1, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil, capacityTrace,
          rejectTrace, finishTrace, popTrace] at *
        omega

theorem bounded_termination {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    ∃ (t : Cpu) (trace : List Access), NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ trace.length ≤ 10000 ∧
      NativeRun initial.rip (continuation initial) initial trace.length t ∧
      (∀ n u, NativeRun initial.rip (continuation initial) initial n u → ∃ k,
        NativeRun initial.rip (continuation initial) u k t ∧ n + k = trace.length) ∧
      (∀ n u, NativeRun initial.rip (continuation initial) initial n u → n < trace.length → ∃ v, NativeStep initial.rip u v) ∧
      (∀ u other, NativeTrace initial.rip (continuation initial) initial other u → u.rip = continuation initial → u = t ∧ other = trace) := by
  obtain ⟨t, trace, full, returned, bound⟩ := bounded_completion entry
  exact ⟨t, trace, full, returned, bound, full.run, fun _ _ run => full.extension returned run,
    fun _ _ run short => full.progress returned run short, fun _ _ run done => run.unique full done returned⟩

theorem rejection_frame {a : Authority} {initial t : Cpu} {trace : List Access}
    (entry : Entry a initial) (run : NativeTrace initial.rip (continuation initial) initial trace t)
    (returned : t.rip = continuation initial) (rejected : (result initial).1 = false) :
    Frame initial t.mem := by
  by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)
  · obtain ⟨u, path, native, abi, frame, _, _⟩ := localRejected entry same
    obtain ⟨equal, _⟩ := run.unique native returned abi.1
    cases equal
    exact frame
  · by_cases known : duplicate initial = true
    · have present : candidateResult initial ≠ 0#64 := (duplicate_result entry).2 known
      obtain ⟨u, path, native, abi, frame, _, _⟩ := duplicateFromEntry entry same present
      obtain ⟨equal, _⟩ := run.unique native returned abi.1
      cases equal
      exact frame
    · have absent : candidateResult initial = 0#64 := by
        by_cases present : candidateResult initial = 0#64
        · exact present
        · exact False.elim (known ((duplicate_result entry).1 present))
      have full : capacity ≤ position (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial initial) := by
        by_cases room : insertionIndex initial < capacity
        · have ref : result initial = (true, replaceAt initial (insertionIndex initial)) := by
            simp [result, reference, duplicate, replaceAt, insertionIndex] at known ⊢
            simp [known]
            exact ⟨by simpa [readNode] using Ne.symm same, room⟩
          rw [ref] at rejected
          contradiction
        · unfold insertionIndex at room
          omega
      obtain ⟨u, path, native, abi, frame, _, _⟩ := fullRejected entry same absent full
      obtain ⟨equal, _⟩ := run.unique native returned abi.1
      cases equal
      exact frame

theorem rejected_lookup_unchanged {a : Authority} {initial t : Cpu} {trace : List Access}
    (entry : Entry a initial) (run : NativeTrace initial.rip (continuation initial) initial trace t)
    (returned : t.rip = continuation initial) (rejected : (result initial).1 = false) :
    ∀ p, (lookupLoan initial).Contains p → t.mem.read p = initial.mem.read p := by
  exact (rejection_frame entry run returned rejected).lookupByte entry

theorem prefix_bound {a : Authority} {initial u : Cpu} {path : List Access}
    (entry : Entry a initial) (run : NativeTrace initial.rip (continuation initial) initial path u) :
    path.length ≤ 10000 := by
  obtain ⟨t, trace, full, returned, bound⟩ := bounded_completion entry
  obtain ⟨k, _, length⟩ := full.extension returned run.run
  omega

end Discv5.CandidateInsert.X86_64
