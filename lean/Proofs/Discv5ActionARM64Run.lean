import Requirements.Discv5ActionARM64
import Proofs.Discv5ActionARM64ABI

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed offset_in)

theorem child_outside {actual : Nat} {s : State} (entry : Entry actual s) :
    ¬ (callerCode s).Contains (childBase s.pc) := by
  intro hc
  have h : (calleeCode s).Contains (childBase s.pc + BitVec.ofNat 64 0) :=
    offset_in entry.childValid (i := 0) (by change 0 < 40; decide)
  exact entry.distinctCode _ hc (by simpa using h)

theorem distinct_links {actual : Nat} {s : State} (entry : Entry actual s) : continuation s ≠ childBase s.pc := by
  intro eq
  have child : (calleeCode s).Contains (childBase s.pc) := by
    have h : (calleeCode s).Contains (childBase s.pc + BitVec.ofNat 64 0) :=
      offset_in entry.childValid (i := 0) (by change 0 < 40; decide)
    simpa using h
  exact entry.continuationOutside.2 (eq.symm ▸ child)

theorem Replay.unique {actual : Nat} {s start t u : State} {e f : List Access} (entry : Entry actual s)
    (left : Replay s.pc (continuation s) start e t) (right : Replay s.pc (continuation s) start f u)
    (outL : ¬ (callerCode s).Contains t.pc) (outR : ¬ (callerCode s).Contains u.pc) : t = u ∧ e = f := by
  have within (i : Fin 35) : (callerCode s).Contains (sitePC s.pc i) := by
    apply offset_in entry.callerValid
    change 4 * i.val < 140
    have := i.isLt
    omega
  induction left generalizing f u with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next i _ _ atPC _ _ => exact (outL (atPC.symm ▸ within i)).elim
  | next i _ _ atPC loaded _ ih =>
    cases right with
    | done => exact (outR (atPC.symm ▸ within i)).elim
    | next j _ _ _ also other =>
      have same := Option.some.inj (loaded.symm.trans also)
      subst_vars
      obtain ⟨endEq, traceEq⟩ := ih other outL outR
      exact ⟨endEq, congrArg (_ :: ·) traceEq⟩

theorem completed_unique (callee : Discv5.Baseline.Equal Discv5.Zero.ARM64.requirements)
    {actual : Nat} {s t u : State} {a b : Transcript} (entry : Entry actual s)
    (space : size s ≤ available s → Discv5.Zero.ARM64.Entry (calleeEntry s))
    (hasChild : ∀ child events, Replay s.pc (continuation s) s events child → child.pc = childBase s.pc →
      child = calleeEntry s ∧ size s ≤ available s)
    (left : Completed s t a) (right : Completed s u b) : t = u ∧ a = b := by
  have outer {m : State} (h : m.pc = continuation s) : ¬ (callerCode s).Contains m.pc := h.symm ▸ entry.continuationOutside.1
  have inner {m : State} (h : m.pc = childBase s.pc) : ¬ (callerCode s).Contains m.pc := h.symm ▸ child_outside entry
  cases left with
  | rejected rA outA =>
    cases right with
    | rejected rB outB =>
      obtain ⟨same, traces⟩ := Replay.unique entry rA rB (outer outA) (outer outB)
      exact ⟨same, congrArg Transcript.rejected traces⟩
    | appended pB atB _ _ _ _ =>
      have equal := (Replay.unique entry rA pB (outer outA) (inner atB)).1
      cases equal
      exact (distinct_links entry (outA.symm.trans atB)).elim
  | appended pA atA _ zA tailA outA =>
    cases right with
    | rejected rB outB =>
      have equal := (Replay.unique entry pA rB (inner atA) (outer outB)).1
      cases equal
      exact (distinct_links entry (outB.symm.trans atA)).elim
    | appended pB atB _ zB tailB outB =>
      obtain ⟨rfl, before⟩ := Replay.unique entry pA pB (inner atA) (inner atB)
      obtain ⟨rfl, fits⟩ := hasChild _ _ pA atA
      obtain ⟨_, _, _, _, _, unique⟩ := callee.termination _ (space fits)
      obtain ⟨stateA, childA⟩ := unique _ _ zA
      obtain ⟨stateB, childB⟩ := unique _ _ zB
      rw [stateA] at tailA
      rw [stateB] at tailB
      obtain ⟨state, after⟩ := Replay.unique entry tailA tailB (outer outA) (outer outB)
      exact ⟨state, by rw [before, childA, childB, after]⟩

def preludeTrace (s : State) : List Access := setupTrace s ++ loadTrace s ++ [plain s 17]

theorem prelude {actual : Nat} {s : State} (entry : Entry actual s) :
    Replay s.pc (continuation s) s (preludeTrace s) (afterCapacity s) :=
  ((setup entry).append (prepare entry)).append (check_capacity entry)

theorem canonical_child {actual : Nat} {s u : State} {events : List Access} (entry : Entry actual s)
    (run : Replay s.pc (continuation s) s events u) (atChild : u.pc = childBase s.pc) :
    u = calleeEntry s ∧ size s ≤ available s := by
  by_cases fits : size s ≤ available s
  · have forward := (prelude entry).append (reserve entry fits)
    exact ⟨(Replay.unique entry run forward (by rw [atChild]; exact child_outside entry) (child_outside entry)).1, fits⟩
  · have returnReady := reject_ready entry (Nat.lt_of_not_ge fits)
    have forward := (prelude entry).append (return_path entry returnReady)
    have equal := (Replay.unique entry run forward (by rw [atChild]; exact child_outside entry) entry.continuationOutside.1).1
    rw [equal, returned_pc] at atChild
    exact (distinct_links entry atChild).elim

def canonicalTrace (s : State) : Transcript :=
  if size s ≤ available s then
    .appended (preludeTrace s ++ reserveTrace s) (Discv5.Zero.ARM64.callTrace (childBase s.pc) (output s) (size s))
      (emitTrace s ++ returnTrace s)
  else .rejected (preludeTrace s ++ returnTrace s)

def returnValue (s : State) : Address := if size s ≤ available s then output s else 0

def finalMemory (s : State) : Memory := if size s ≤ available s then recordMemory s else (pushed s 6).mem

theorem canonical_run (callee : Discv5.Baseline.Equal Discv5.Zero.ARM64.requirements)
    {actual : Nat} {s : State} (entry : Entry actual s) :
    ∃ t fromBody, Completed s t (canonicalTrace s) ∧ ReadyToReturn s fromBody ∧ t = returned s fromBody ∧
      t.mem = finalMemory s ∧ t.readReg64 .x0 = returnValue s ∧ UnmodifiedScratch s fromBody ∧ SameAmbient s fromBody := by
  by_cases fits : size s ≤ available s
  · obtain ⟨child, ran, mem, pc, kept⟩ := zero_replay callee entry fits
    obtain ⟨write, ready⟩ := emit entry fits pc mem kept
    let out := returned s (emitted s child)
    have forward := (prelude entry).append (reserve entry fits)
    have back := write.append (return_path entry ready)
    refine ⟨out, emitted s child, ?_, ready, rfl, ?_, ?_, emitted_regs kept, emitted_ambient kept⟩
    · rw [canonicalTrace, if_pos fits]
      exact .appended forward rfl rfl ran back (returned_pc _ _)
    · rw [finalMemory, if_pos fits]
      rfl
    · rw [returnValue, if_pos fits]
      rfl
  · have ready := reject_ready entry (Nat.lt_of_not_ge fits)
    let out := returned s (afterCapacity s)
    refine ⟨out, afterCapacity s, ?_, ready, rfl, ?_, ?_, preparation_regs s, preparation_ambient s⟩
    · rw [canonicalTrace, if_neg fits]
      exact .rejected ((prelude entry).append (return_path entry ready)) (returned_pc _ _)
    · rw [finalMemory, if_neg fits]
      rfl
    · rw [returnValue, if_neg fits]
      rfl

end Discv5.Action.ARM64
