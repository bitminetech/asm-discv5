import Proofs.Discv5SessionPutARM64StackNeutral
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.SessionFind.ARM64
set_option linter.unusedSimpArgs false

def Nonframe (e : Access) : Prop := e.write = none ∧ ∀ p, e.read ≠ some (p,16)

theorem compare_events_nonframe (base left right : Address) :
    ∀ e ∈ compareEvents base left right, Nonframe e := by
  intro e member
  simp only [compareEvents, List.mem_map] at member
  obtain ⟨⟨pc,read⟩,_,rfl⟩ := member
  cases read <;> simp [Nonframe]

theorem probe_nonframe (s : State) (i : Nat) : ∀ e ∈ probeTrace s i, Nonframe e := by
  intro e member
  simp only [probeTrace] at member
  split at member <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals try simp only [idTrace, endpointTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' split at member
  all_goals try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals try simp only [or_assoc] at member
  all_goals rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    try (subst e; simp [Nonframe,Discv5.SessionFind.ARM64.event])
  all_goals try simp [Nonframe,Discv5.SessionFind.ARM64.event]
  all_goals try (rcases h with h | h <;> first | exact compare_events_nonframe _ _ _ _ h | (subst e; simp [Nonframe,Discv5.SessionFind.ARM64.event]))
  all_goals first | exact compare_events_nonframe _ _ _ _ h | contradiction

theorem scan_nonframe (s : State) (index count : Nat) : ∀ e ∈ scanTrace s index count, Nonframe e := by
  induction count generalizing index with
  | zero => simp [scanTrace, event, Nonframe]
  | succ count ih =>
    intro e member
    simp only [scanTrace, List.mem_append] at member
    rcases member with probe | rest
    · exact probe_nonframe s index e probe
    · split at rest <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at rest
      · rcases rest with rfl|rfl <;> simp [Nonframe,Discv5.SessionFind.ARM64.event]
      · rcases rest with front | tail
        · rcases front with rfl|rfl|rfl <;> simp [Nonframe,Discv5.SessionFind.ARM64.event]
        · exact ih (index+1) e tail
def findPrepareTail (s : State) : List Discv5.SessionFind.ARM64.Access :=
  [⟨s.pc + 4#64,none,none⟩] ++ Discv5.Bucket.ARM64.saveTrace s 5 ++
    [event s.pc 7, event s.pc 8, event s.pc 9, ⟨Discv5.SessionFind.ARM64.sitePC s.pc 10,some (context s,8),none⟩,
      event s.pc 11, event s.pc 12, event s.pc 13, event s.pc 14, event s.pc 15, event s.pc 16]

theorem find_prepare_tail_quiet (s : State) : ∀ e ∈ findPrepareTail s,
    e.write ≠ some ((s.sp-96#64)-96#64,16) ∧ e.read ≠ some (s.sp-96#64,16) := by
  intro e member
  simp only [findPrepareTail, Discv5.Bucket.ARM64.saveTrace, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals try contradiction
  all_goals try (rcases h with h | h)
  all_goals try subst e
  all_goals simp [event,Discv5.Bucket.ARM64.stack]
  all_goals bv_decide

theorem find_restore_body_quiet (s : State) : ∀ e ∈ Discv5.SessionFind.ARM64.restoreTrace s 5,
    e.write ≠ some ((s.sp-96#64)-96#64,16) ∧ e.read ≠ some (s.sp-96#64,16) := by
  intro e member
  simp only [Discv5.SessionFind.ARM64.restoreTrace, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at member
  rcases member with h|h|h|h|h|h
  all_goals try contradiction
  all_goals try subst e
  all_goals simp [Discv5.SessionFind.ARM64.restoreEvent, Discv5.Bucket.ARM64.slot,
    Discv5.SessionFind.ARM64.stack]
  all_goals bv_decide

theorem checked_find_restore_body_prefix_stack {initial first u : State}
    (entry : Discv5.SessionFind.ARM64.Entry initial)
    (cursor : Discv5.SessionFind.ARM64.Cursor initial 35 first)
    {prior : List Discv5.SessionFind.ARM64.Access}
    (segment : Discv5.SessionFind.ARM64.Replay initial.pc (returnPC initial) first prior u)
    (bound : prior.length ≤ (Discv5.SessionFind.ARM64.restoreTrace initial 5).length) :
    u.sp = initial.sp-96#64 := by
  have run := (Discv5.SessionFind.ARM64.classified_popBody entry cursor 5 (by decide)).1
  have sp : first.sp = initial.sp-96#64 := cursor.sp
  have quiet := find_restore_body_quiet initial
  have tsafe : ∀ e ∈ Discv5.SessionFind.ARM64.restoreTrace initial 5,
      e.write ≠ some (first.sp-96#64,16) ∧ e.read ≠ some (first.sp,16) := by simpa [sp] using quiet
  exact (find_framequiet_bounded_prefix run tsafe segment bound).trans sp

theorem find_finish_prefix_stack {initial first u : State} (entry : Discv5.SessionFind.ARM64.Entry initial)
    (cursor : Discv5.SessionFind.ARM64.Cursor initial 35 first)
    {prior : List Discv5.SessionFind.ARM64.Access}
    (segment : Discv5.SessionFind.ARM64.Replay initial.pc (returnPC initial) first prior u)
    (bound : prior.length ≤ (Discv5.SessionFind.ARM64.finishTrace initial).length) :
    u.sp = initial.sp-96#64 ∨ u.sp = initial.sp := by
  have bodyLen : (Discv5.SessionFind.ARM64.restoreTrace initial 5).length = 5 := rfl
  have finishLen : (Discv5.SessionFind.ARM64.finishTrace initial).length = 7 := rfl
  by_cases short : prior.length ≤ 5
  · left
    exact checked_find_restore_body_prefix_stack entry cursor segment (by rw [bodyLen]; exact short)
  · right
    obtain ⟨final,run,restored,_⟩ := Discv5.SessionFind.ARM64.classified_finish entry cursor
    have suffix := run.bounded_suffix segment bound
    have len : prior.length = 6 ∨ prior.length = 7 := by rw [finishLen] at bound; omega
    have safe : ∀ e ∈ (Discv5.SessionFind.ARM64.finishTrace initial).drop prior.length,
        e.write = none ∧ ∀ p, e.read ≠ some (p,16) := by
      intro e member
      rcases len with six | seven
      · simp [Discv5.SessionFind.ARM64.finishTrace, Discv5.SessionFind.ARM64.restoreTrace, six] at member
        subst e; simp
      · simp [Discv5.SessionFind.ARM64.finishTrace, Discv5.SessionFind.ARM64.restoreTrace, seven] at member
    have eq := find_nonframe_bounded_prefix suffix safe (Discv5.SessionFind.ARM64.FindClassified.erase suffix) (Nat.le_refl _)
    exact eq.symm.trans restored.stack

theorem find_prepare_prefix_stack {s u : State} (entry : Discv5.SessionFind.ARM64.Entry s)
    {prior : List Discv5.SessionFind.ARM64.Access}
    (segment : Discv5.SessionFind.ARM64.Replay s.pc (returnPC s) s prior u)
    (bound : prior.length ≤ (prepareTrace s).length) : u.sp = s.sp ∨ u.sp = s.sp-96#64 := by
  obtain ⟨ready,full,_⟩ := Discv5.SessionFind.ARM64.classified_prepare entry
  have shape : prepareTrace s = ⟨s.pc,none,some (s.sp-96#64,16)⟩ :: findPrepareTail s := by
    simp [prepareTrace,Discv5.Bucket.ARM64.setupTrace,Discv5.Bucket.ARM64.stack,findPrepareTail]
  have first := Discv5.SessionFind.ARM64.initial_pair entry
  have fullTail : FindClassified s.pc (returnPC s) (Discv5.Bucket.ARM64.firstPushed s) (findPrepareTail s) ready := by
    have suffix := full.bounded_suffix first (by rw [shape]; simp)
    simpa [shape] using suffix
  cases segment with
  | done => exact Or.inl rfl
  | @next current other k seen live away fetched more =>
    have one := Discv5.SessionFind.ARM64.Replay.next live away fetched (.done _)
    have firstState := find_replay_same_length one first (by simp)
    rw [firstState] at more
    right
    have quiet := find_prepare_tail_quiet s
    have sp : (Discv5.Bucket.ARM64.firstPushed s).sp = s.sp-96#64 := rfl
    have tsafe : ∀ e ∈ findPrepareTail s,
        e.write ≠ some ((Discv5.Bucket.ARM64.firstPushed s).sp-96#64,16) ∧
        e.read ≠ some ((Discv5.Bucket.ARM64.firstPushed s).sp,16) := by simpa [sp] using quiet
    have got := find_framequiet_bounded_prefix fullTail tsafe more (by rw [shape] at bound; simpa using bound)
    exact got.trans sp

theorem checked_find_scan_prefix_stack {initial start u : State} (entry : Discv5.SessionFind.ARM64.Entry initial)
    {remaining index : Nat} (bound : index + (remaining + 1) ≤ Discv5.SessionFind.slotCount)
    (ready : Discv5.SessionFind.ARM64.LoopState initial start 17 index (remaining + 1))
    {prior : List Discv5.SessionFind.ARM64.Access}
    (segment : Discv5.SessionFind.ARM64.Replay initial.pc (Discv5.SessionFind.ARM64.returnPC initial) start prior u)
    (lengthBound : prior.length ≤ (Discv5.SessionFind.ARM64.scanTrace initial index (remaining + 1)).length) :
    u.sp = start.sp := by
  obtain ⟨finish,run,_,_⟩ := Discv5.SessionFind.ARM64.classified_scan _root_.ARM64.discv5_equal.equal entry remaining index start bound ready
  exact find_nonframe_bounded_prefix run (scan_nonframe initial index (remaining+1)) segment lengthBound

theorem checked_find_all_prefix_stack {s t u : State} {trace prior : List Discv5.SessionFind.ARM64.Access}
    (entry : Discv5.SessionFind.ARM64.Entry s) (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (segment : Discv5.SessionFind.ARM64.Replay s.pc (returnPC s) s prior u) :
    u.sp = s.sp ∨ u.sp = s.sp-96#64 := by
  have traceEq := (Discv5.SessionFind.ARM64.verified_completed _root_.ARM64.discv5_equal.equal entry done).2
  obtain ⟨tail,eq,_⟩ := done.1.prefix done.2.1 segment
  have total : prior.length ≤ (Discv5.SessionFind.ARM64.fullTrace s).length := by
    rw [← traceEq,eq, List.length_append]; omega
  obtain ⟨ready,prep,readyLoop⟩ := Discv5.SessionFind.ARM64.classified_prepare entry
  have readyCount : Discv5.SessionFind.ARM64.LoopState s ready 17 0 (255+1) := readyLoop
  obtain ⟨before,scan,exit,_⟩ := Discv5.SessionFind.ARM64.classified_scan _root_.ARM64.discv5_equal.equal entry 255 0 ready (by decide) readyCount
  let a := (prepareTrace s).length
  let b := (scanTrace s 0 Discv5.SessionFind.slotCount).length
  have fullLen : (Discv5.SessionFind.ARM64.fullTrace s).length = a+b+(finishTrace s).length := by
    simp [Discv5.SessionFind.ARM64.fullTrace,a,b,List.length_append,Nat.add_assoc]
  by_cases early : prior.length ≤ a
  · exact find_prepare_prefix_stack entry segment early
  · have enoughA : a ≤ prior.length := by omega
    obtain ⟨mid,first,rest⟩ := find_replay_split segment a enoughA
    have midEq : mid = ready := find_replay_same_length first (Discv5.SessionFind.ARM64.FindClassified.erase prep) (by simp only [List.length_take]; change min a prior.length = a; exact Nat.min_eq_left enoughA)
    subst mid
    by_cases middle : (prior.drop a).length ≤ b
    · have same := checked_find_scan_prefix_stack entry (index := 0) (remaining := 255) (by decide) readyCount rest (by simpa [b] using middle)
      right
      exact same.trans readyCount.cursor.sp
    · have enoughB : b ≤ (prior.drop a).length := by omega
      obtain ⟨last,second,finish⟩ := find_replay_split rest b enoughB
      have lastEq : last = before := find_replay_same_length second (Discv5.SessionFind.ARM64.FindClassified.erase scan) (by simp only [List.length_take]; change min b (prior.drop a).length = b; exact Nat.min_eq_left enoughB)
      subst last
      have remain : ((prior.drop a).drop b).length ≤ (finishTrace s).length := by
        simp only [List.length_drop] at *
        rw [fullLen] at total
        omega
      exact (find_finish_prefix_stack entry exit finish remain).elim (fun h => Or.inr h) (fun h => Or.inl h)

end Discv5.SessionPut.ARM64
