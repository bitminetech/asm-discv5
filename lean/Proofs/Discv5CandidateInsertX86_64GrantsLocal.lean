import Proofs.Discv5CandidateInsertX86_64Grants

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem local_trace_granted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨eq, sites, callee, post, _, complete⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have matched : EqualBranched initial b true := by simpa [same] using split
  obtain ⟨t, tail, abi, _, _, _⟩ := reject entry matched
  refine ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
      (NativeTrace.ofReplay call)).append callee).append ((NativeTrace.ofReplay branch).append tail), abi.1, ?_⟩
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with (((prepMem | setupMem) | callMem) | equalMem) | branchMem | tailMem
  · exact prepare_trace_granted entry e prepMem
  · exact equal_setup_granted entry e setupMem
  · subst e
    exact call_event_granted entry 14 (by decide +kernel)
  · exact equal_trace_granted entry ready complete e equalMem
  · exact (plain_traces_granted entry).1 e branchMem
  · exact reject_trace_granted entry e tailMem

theorem local_universal_granted {a : Authority} {initial t : Cpu} {trace : List Access}
    (entry : Entry a initial)
    (same : identifier initial.mem (localId initial) = identifier initial.mem (node initial))
    (run : NativeTrace initial.rip (continuation initial) initial trace t)
    (returned : t.rip = continuation initial) : ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨u, path, witness, done, grants⟩ := local_trace_granted entry same
  obtain ⟨_, equal⟩ := run.unique witness returned done
  rw [equal]
  exact grants

theorem duplicate_trace_granted {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (present : candidateResult initial ≠ 0#64) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ ∀ e ∈ trace, EventGranted a initial e := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨eq, sites, callee, post, _, complete⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have unmatched : EqualBranched initial b false := by simpa [different] using split
  obtain ⟨f, setupFind, findReady⟩ := findSetup entry unmatched
  obtain ⟨findCall, _, _, _⟩ := enter_find entry findReady
  obtain ⟨q, findTrace, findNative, findPostState, _, findComplete⟩ := findPost entry findReady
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
  intro e member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with (((prepMem | setupMem) | callMem) | equalMem) |
    ((branchMem | setupFindMem) | findCallMem | findMem | findBranchMem | tailMem)
  · exact prepare_trace_granted entry e prepMem
  · exact equal_setup_granted entry e setupMem
  · subst e; exact call_event_granted entry 14 (by decide +kernel)
  · exact equal_trace_granted entry ready complete e equalMem
  · exact (plain_traces_granted entry).1 e branchMem
  · exact (plain_traces_granted entry).2.1 e setupFindMem
  · subst e; exact call_event_granted entry 19 (by decide +kernel)
  · exact find_trace_granted entry findReady findComplete e findMem
  · exact (plain_traces_granted entry).2.2.1 e findBranchMem
  · exact reject_trace_granted entry e tailMem

end Discv5.CandidateInsert.X86_64
