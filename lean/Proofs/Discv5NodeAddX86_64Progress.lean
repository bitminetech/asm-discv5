import Proofs.Discv5NodeAddX86_64InstallProgress

namespace Discv5.NodeAdd.X86_64

open X86 Discv5.Baseline Discv5.NodeAdd

theorem Replay.completion_suffix {base stop : Val} {s a b : Cpu} {xs ys : List Access}
    (left : Replay base stop s xs a) (right : Replay base stop s ys b)
    (returned : b.rip = stop) : ∃ rest, ys = xs ++ rest ∧ Replay base stop a rest b := by
  induction left generalizing b ys with
  | done => exact ⟨_, rfl, right⟩
  | next _ outside fetched _ ih =>
    cases right with
    | done => exact False.elim (outside returned)
    | next _ _ other rest =>
      cases Option.some.inj (fetched.symm.trans other)
      obtain ⟨tail, eq, replay⟩ := ih rest returned
      exact ⟨tail, by simp [eq], replay⟩

theorem Replay.completed_unique {base stop : Val} {s a b : Cpu} {xs ys : List Access}
    (left : Replay base stop s xs a) (right : Replay base stop s ys b)
    (ar : a.rip = stop) (br : b.rip = stop) : a = b ∧ xs = ys := by
  induction left generalizing b ys with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact False.elim (outside ar)
  | next _ outside fetched _ ih =>
    cases right with
    | done => exact False.elim (outside br)
    | next _ _ other rest =>
      cases Option.some.inj (fetched.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest ar br
      exact ⟨rfl, rfl⟩

theorem native_progress {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∃ finished trace, Replay initial.rip (continuation initial) initial trace finished ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ trace.length ≤ 256970 := by
  by_cases rejected : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 = 0#64
  · obtain ⟨t, events, path, rip, _, rsp, rbx, rbp, r12, r13, r14, r15, unchanged, rejectedBound⟩ := rejected_execution entry rejected
    refine ⟨t, events, path, rsp, rip, ⟨rbx, rbp, r12, r13, r14, r15⟩, ?_, ?_, by omega⟩
    all_goals intro p away _ _; exact unchanged p away
  · by_cases self : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 ≠ 0#64
    · obtain ⟨t, events, path, rip, _, rsp, rbx, rbp, r12, r13, r14, r15, unchanged, rejectedBound⟩ := self_rejected_execution entry rejected self
      refine ⟨t, events, path, rsp, rip, ⟨rbx, rbp, r12, r13, r14, r15⟩, ?_, ?_, by omega⟩
      all_goals intro p away _ _; exact unchanged p away
    · obtain ⟨child, run, childPath⟩ := endpoint_completed entry
      have status := congrArg Prod.fst run.2.2.2.2
      rw [endpoint_fields entry] at status
      change child.regs.rax = _ at status
      have accepted : child.regs.rax ≠ 0#64 := by rw [status]; exact rejected
      obtain ⟨_, setupPath, _, setupLength⟩ := equal_prepare entry run accepted
      have callPath := native_equal_call entry run accepted
      obtain ⟨final, sites, _, equalDone, equalPath, equalLength, semantic, _, _⟩ := equal_completed entry run
      have different : final.regs.rax = 0#64 := by
        rw [semantic, equal_reference_original entry run]
        exact Classical.not_not.mp self
      obtain ⟨_, findSetup, _, findLength⟩ := find_prepare entry run equalDone different
      have findCall := native_find_call entry run equalDone different
      obtain ⟨found, childEvents, events, findDone, findPath, _, findBound, _, _, _, _⟩ :=
        native_find_completed entry run equalDone
      have before := ((((((native_frame entry).append (native_setup entry).1).append
        (native_endpoint_call entry)).append childPath).append setupPath).append callPath).append equalPath
      have upToFind := (before.append findSetup).append findCall |>.append findPath
      have endpointBound := Discv5.ENREndpoint.X86_64.expected_bound
        (Discv5.ENREndpoint.X86_64.fields (endpointCallState initial).mem
          (Discv5.ENREndpoint.X86_64.source (endpointCallState initial)))
      cases selection : findIndex initial enr with
      | none =>
        obtain ⟨finished, trace, tail, rsp, rip, kept, frame, slotFrame, absentBound⟩ := native_absent_completed entry run equalDone findDone rejected selection
        refine ⟨finished, _, upToFind.append tail, rsp, rip, kept, frame, slotFrame, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          Discv5.ENREndpoint.X86_64.fullTrace, prologueTrace, setupLength, equalLength, findLength]
        omega
      | some i =>
        obtain ⟨finished, trace, tail, result, rsp, rip, kept, frame, slotFrame, knownBound⟩ := native_known_completed entry run equalDone findDone rejected selection
        refine ⟨finished, _, upToFind.append tail, rsp, rip, kept, ?_, ?_, ?_⟩
        · intro p away table _; exact frame p away table
        · intro p away selected _
          rw [result] at selected
          exact slotFrame p away selected
        · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
            Discv5.ENREndpoint.X86_64.fullTrace, prologueTrace, setupLength, equalLength, findLength]
          omega


theorem native_prefix_progress {g : Grants} {initial middle : Cpu} {events : List Access}
    (entry : Entry g initial enr)
    (path : Replay initial.rip (continuation initial) initial events middle) :
    ∃ finished suffix, Replay initial.rip (continuation initial) middle suffix finished ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) := by
  obtain ⟨finished, all, full, rsp, rip, kept, frame, slotFrame, bound⟩ := native_progress entry
  obtain ⟨suffix, _, rest⟩ := path.completion_suffix full rip
  exact ⟨finished, suffix, rest, rsp, rip, kept, frame, slotFrame⟩



theorem timer_word_outside_stack {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {j : Nat} (hj : j < 8) :
    ¬(stack initial).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) := by
  have member : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have inside : (refreshLoan initial).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) :=
    Discv5.Bucket.X86_64.offset_in (entry.writeValid _ member) hj
  intro hit
  exact entry.portableSeparate (refreshLoan initial) (by simp) (stack initial)
    (List.mem_append_left _ (by simp)) _ inside hit

theorem timer_word_outside_table {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {j : Nat} (hj : j < 8) :
    ¬(tableLoan initial).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) := by
  have member : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have inside : (refreshLoan initial).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) :=
    Discv5.Bucket.X86_64.offset_in (entry.writeValid _ member) hj
  intro hit
  exact refresh_table_apart entry _ inside hit

theorem native_known_timer_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (selected : findIndex initial enr = some i) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.regs.rax = slotAddress (view initial) i ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧
      finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      finished.mem.readSize .q (stateBase initial+168#64) = initial.mem.readSize .q (stateBase initial+168#64) := by
  obtain ⟨finished, trace, path, result, rsp, rip, kept, frame, slotFrame, knownBound⟩ :=
    native_known_completed entry run equalDone done accepted selected
  refine ⟨finished, trace, path, result, rsp, rip, kept, ?_⟩
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j hj
  exact frame _ (timer_word_outside_stack entry hj) (timer_word_outside_table entry hj)


theorem native_prefix_uniform_bound {g : Grants} {initial middle : Cpu} {events : List Access}
    (entry : Entry g initial enr)
    (path : Replay initial.rip (continuation initial) initial events middle) :
    events.length ≤ 256970 := by
  obtain ⟨finished, all, full, _, rip, _, _, _, bound⟩ := native_progress entry
  obtain ⟨suffix, eq, _⟩ := path.completion_suffix full rip
  rw [eq, List.length_append] at bound
  omega

/-- Every real prefix belongs to one finite completed execution. The bound here
is input-dependent; a separate concrete uniform bound remains necessary. -/
theorem native_prefix_finite {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∃ bound, ∀ middle events,
      Replay initial.rip (continuation initial) initial events middle → events.length ≤ bound := by
  obtain ⟨finished, all, full, _, rip, _, _, _, _⟩ := native_progress entry
  refine ⟨all.length, ?_⟩
  intro middle events path
  obtain ⟨suffix, eq, _⟩ := path.completion_suffix full rip
  rw [eq, List.length_append]
  omega

end Discv5.NodeAdd.X86_64
