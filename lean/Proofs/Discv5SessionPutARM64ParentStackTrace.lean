import Proofs.Discv5SessionPutARM64FindStackTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

def parentPrepareTail (base : Address) (s : State) : List Access :=
  [⟨sitePC base (1 : Site),none,none⟩] ++ saveEvents s 5 ++ argEvents base 0 8

theorem parent_prepare_tail_quiet (base : Address) (s : State) : ∀ e ∈ parentPrepareTail base s,
    e.write ≠ some ((s.sp-96#64)-96#64,16) ∧ e.read ≠ some (s.sp-96#64,16) := by
  intro e member
  simp only [parentPrepareTail,saveEvents,argEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals try contradiction
  all_goals try (rcases h with h|h)
  all_goals try subst e
  all_goals simp [Discv5.Bucket.ARM64.stack]
  all_goals bv_decide

def Nonpair (e : Access) : Prop := (∀ p, e.write ≠ some (p,16)) ∧ ∀ p, e.read ≠ some (p,16)

theorem copy_trace_nonpair {cb cs : Address} {s t : State} {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s events t) : ∀ e ∈ events.map copyAccess, Nonpair e := by
  induction run with
  | done => simp
  | @next current final i tail live away fetched rest ih =>
    simp only [List.map_cons,List.mem_cons]
    intro e he
    rcases he with rfl | he
    · unfold copyAccess Discv5.Copy.ARM64.observe
      repeat' split <;> simp [Nonpair]
    · exact ih e he

theorem select_loan_nonpair {base table scratch : Address} {e : Access}
    (loan : SelectLoan base table scratch e) : Nonpair e := by
  obtain ⟨write,read⟩ := select_loan_nonframe loan
  exact ⟨by intro p; rw [write]; simp,read⟩

theorem parent_middle_nonpair {base table scratch : Address} {scan setup tail1 : List Access}
    {v q : State} {ca cb : List Discv5.Copy.ARM64.Observation} {ca0 ca1 cb0 cb1 : State} {cba csa cbb csb : Address}
    (scanSafe : ∀ e ∈ scan, SelectLoan base table scratch e)
    (setupEq : setup = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩])
    (tailEq : tail1 = [⟨sitePC base (39 : Site),none,none⟩,⟨sitePC base (40 : Site),none,none⟩,⟨sitePC base (41 : Site),none,none⟩])
    (runA : Discv5.Copy.ARM64.Replay cba csa ca0 ca ca1)
    (runB : Discv5.Copy.ARM64.Replay cbb csb cb0 cb cb1) :
    ∀ e ∈ (scan ++ setup) ++ ([observe v (.bl (-7112))] ++ ca.map copyAccess) ++ tail1 ++
      ([observe q (.bl (-7128))] ++ cb.map copyAccess), Nonpair e := by
  intro e member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with h|h|h|h|h|h|h
  · exact select_loan_nonpair (scanSafe e h)
  · rw [setupEq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [Nonpair]
  · subst e; simp [Nonpair,observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe]
  · exact copy_trace_nonpair runA e h
  · rw [tailEq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [Nonpair]
  · subst e; simp [Nonpair,observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe]
  · exact copy_trace_nonpair runB e h

theorem parent_linked_find_prefix_stack {base stop : Address} {s t u : State} {events prior : List Access}
    (entry : Discv5.SessionFind.ARM64.Entry s) (done : Discv5.SessionFind.ARM64.Completed s t events)
    (outside : ¬Discv5.SessionFind.ARM64.CodeRegion s stop)
    (segment : Replay base stop s prior u) (bound : prior.length ≤ events.length) :
    u.sp = s.sp ∨ u.sp = s.sp-96#64 := by
  have full := Discv5.SessionFind.ARM64.classified_completed entry done
  obtain ⟨v,childFirst,_⟩ := full.take_prefix prior.length bound
  have out : ∀ e ∈ events.take prior.length, e.pc ≠ stop := by
    intro e member
    exact find_trace_outside entry done outside e (List.mem_of_mem_take member)
  have parent := find_classified_patch (base := base) childFirst out
  have eq : u = v := (replay_same_length segment parent.replay (by simp [List.length_take, Nat.min_eq_left bound])).1
  subst v
  exact checked_find_all_prefix_stack entry done (Discv5.SessionFind.ARM64.FindClassified.erase childFirst)

theorem parent_write_prefix_quiet (base : Address) (s : State)
    (keyA : s.readReg64 (.gpr 21) ≠ s.sp)
    (keyB : s.readReg64 (.gpr 22) ≠ s.sp)
    (slotA : s.readReg64 (.gpr 23)+72#64 ≠ s.sp-96#64)
    (slotB : s.readReg64 (.gpr 23)+88#64 ≠ s.sp-96#64) :
    ∀ e ∈ (writeEvents base s).take 15,
      e.write ≠ some (s.sp-96#64,16) ∧ e.read ≠ some (s.sp,16) := by
  intro e member
  simp [writeEvents, restoreEvents, or_assoc] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals try contradiction
  all_goals try (rcases h with h|h)
  all_goals try subst e
  all_goals simp [keyA,keyB,slotA,slotB,restoreOffset]
  all_goals bv_decide

theorem parent_write_separation {base stop : Address} {s w : State} (policy : EntryPolicy base stop s)
    (sp : w.sp = s.sp-96#64) (k1 : w.readReg64 (.gpr 21) = s.readReg64 .x3)
    (k2 : w.readReg64 (.gpr 22) = s.readReg64 .x4)
    (slot : w.readReg64 (.gpr 23) = selectedAtEntry s) :
    w.readReg64 (.gpr 21) ≠ w.sp ∧ w.readReg64 (.gpr 22) ≠ w.sp ∧
    w.readReg64 (.gpr 23)+72#64 ≠ w.sp-96#64 ∧ w.readReg64 (.gpr 23)+88#64 ≠ w.sp-96#64 := by
  have ka := (policy.inputSafety.writeKey 0 (by decide)).1
  have kb := (policy.inputSafety.readKey 0 (by decide)).1
  have sa := (policy.writeSafety.writes 72 (by simp) 0 (by decide)).1
  have sb := (policy.writeSafety.writes 88 (by simp) 0 (by decide)).1
  simp only [BitVec.add_zero] at ka kb sa sb
  refine ⟨?_,?_,?_,?_⟩
  · rw [k1,sp]; intro eq; apply ka; exact ⟨0,by decide,by simpa [Discv5.Bucket.ARM64.stack] using eq⟩
  · rw [k2,sp]; intro eq; apply kb; exact ⟨0,by decide,by simpa [Discv5.Bucket.ARM64.stack] using eq⟩
  · rw [slot,sp]; intro eq; apply sa
    simp only [findEntryProxy,Discv5.SessionFind.ARM64.stack,Discv5.Bucket.ARM64.stack,
      Region.Contains] at *
    rw [eq]; simp
  · rw [slot,sp]; intro eq; apply sb
    simp only [findEntryProxy,Discv5.SessionFind.ARM64.stack,Discv5.Bucket.ARM64.stack,
      Region.Contains] at *
    rw [eq]; simp

theorem parent_write_prefix_stack {base stop : Address} {s t u : State} {prior : List Access}
    (run : PatchClassified base stop s (writeEvents base s) t) (finalSP : t.sp = s.sp+96#64)
    (keyA : s.readReg64 (.gpr 21) ≠ s.sp) (keyB : s.readReg64 (.gpr 22) ≠ s.sp)
    (slotA : s.readReg64 (.gpr 23)+72#64 ≠ s.sp-96#64)
    (slotB : s.readReg64 (.gpr 23)+88#64 ≠ s.sp-96#64)
    (segment : Replay base stop s prior u) (bound : prior.length ≤ (writeEvents base s).length) :
    u.sp = s.sp ∨ u.sp = s.sp+96#64 := by
  have fullLen : (writeEvents base s).length = 17 := by simp [writeEvents,restoreEvents]
  by_cases short : prior.length ≤ 15
  · left
    obtain ⟨mid,first,_⟩ := run.take_prefix 15 (by rw [fullLen]; decide)
    have quiet := parent_write_prefix_quiet base s keyA keyB slotA slotB
    exact parent_framequiet_bounded_prefix first quiet segment (by simp [List.length_take, fullLen]; exact short)
  · right
    have suffix := run.bounded_suffix segment bound
    have len : prior.length = 16 ∨ prior.length = 17 := by rw [fullLen] at bound; omega
    have safe : ∀ e ∈ (writeEvents base s).drop prior.length, e.write = none ∧ ∀ p, e.read ≠ some (p,16) := by
      intro e member
      rcases len with sixteen | seventeen
      · simp [writeEvents,restoreEvents,sixteen] at member
        subst e; simp
      · simp [writeEvents,restoreEvents,seventeen] at member
    have eq := classified_nonframe_bounded_prefix suffix safe suffix.replay (Nat.le_refl _)
    exact eq.symm.trans finalSP

theorem parent_prepare_prefix_stack {base stop : Address} {s u : State} (policy : EntryPolicy base stop s)
    {prior : List Access} (segment : Replay base stop s prior u)
    (bound : prior.length ≤ (prologueEvents s base ++ argEvents base 0 8).length) :
    u.sp = s.sp ∨ u.sp = s.sp-96#64 := by
  obtain ⟨ready,full,_⟩ := entry_to_find_classified policy.loaded policy.running policy.pc
    (fun i hi => policy.stops i (by omega)) policy.lower policy.aligned policy.separate policy.writable
  have left : s.mem.canWrite (s.sp-96#64) 8 = true := by
    have h := policy.writable 0 (by decide)
    simpa [Discv5.Bucket.ARM64.stack] using h
  have right : s.mem.canWrite (s.sp-96#64+8#64) 8 = true := by
    have h := policy.writable 1 (by decide)
    simpa [Discv5.Bucket.ARM64.stack] using h
  have first := prologue_first policy.loaded policy.running policy.pc (policy.pc ▸ policy.stops 0 (by decide))
    (Discv5.Bucket.ARM64.sp_aligned policy.aligned) left right
  have shape : prologueEvents s base ++ argEvents base 0 8 =
      ⟨s.pc,none,some (s.sp-96#64,16)⟩ :: parentPrepareTail base s := by
    simp [prologueEvents,parentPrepareTail,List.append_assoc]
  have tail : PatchClassified base stop (Discv5.Bucket.ARM64.firstPushed s) (parentPrepareTail base s) ready := by
    have suffix := full.bounded_suffix first (by rw [shape]; simp)
    simpa [shape] using suffix
  cases segment with
  | done => exact Or.inl rfl
  | @next current other i seen live away fetched more =>
    have one := Replay.next live away fetched (.done _)
    have firstState := (replay_same_length one first (by simp)).1
    rw [firstState] at more
    right
    have sp : (Discv5.Bucket.ARM64.firstPushed s).sp = s.sp-96#64 := rfl
    have quiet := parent_prepare_tail_quiet base s
    have tsafe : ∀ e ∈ parentPrepareTail base s,
        e.write ≠ some ((Discv5.Bucket.ARM64.firstPushed s).sp-96#64,16) ∧
        e.read ≠ some ((Discv5.Bucket.ARM64.firstPushed s).sp,16) := by simpa [sp] using quiet
    have got := parent_framequiet_bounded_prefix tail tsafe more (by rw [shape] at bound; simpa using bound)
    exact got.trans sp
end Discv5.SessionPut.ARM64
