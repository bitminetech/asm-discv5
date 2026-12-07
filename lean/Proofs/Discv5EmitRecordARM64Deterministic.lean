import Proofs.Discv5EmitRecordARM64Run

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access offset_in)

set_option maxRecDepth 5000
set_option maxHeartbeats 850000

def BodyExit (s : State) (stop : Address) : Prop :=
  stop = continuation s ∨ ¬ (callerCode s).Contains stop

private theorem site_inside {actual : Nat} {s : State} (entry : Entry actual s) (i : Site) :
    (callerCode s).Contains (sitePC s.pc i) :=
  offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by
    change 4 * i.val < 108
    have := i.isLt
    omega)

theorem replay_unique {actual : Nat} {s initial : State} (entry : Entry actual s)
    {a b : State} {left right : List Access}
    (one : Replay s.pc (continuation s) initial left a)
    (two : Replay s.pc (continuation s) initial right b)
    (stoppedA : BodyExit s a.pc) (stoppedB : BodyExit s b.pc) :
    a = b ∧ left = right := by
  induction one generalizing b right with
  | done current =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next i _ internal pc _ _ =>
      exact False.elim (stoppedA.elim internal (fun outside => outside (pc.symm ▸ site_inside entry i)))
  | next i live internal pc fetched tail ih =>
    cases two with
    | done => exact False.elim (stoppedB.elim internal (fun outside => outside (pc.symm ▸ site_inside entry i)))
    | next j _ _ _ other rest =>
      rw [fetched] at other
      obtain rfl := Option.some.inj other
      obtain ⟨same, events⟩ := ih rest stoppedA stoppedB
      exact ⟨same, congrArg (List.cons _) events⟩

theorem action_outside {actual : Nat} {s : State} (entry : Entry actual s) :
    ¬(callerCode s).Contains (actionPC s.pc) := by
  intro inside
  have apc := (action_layout entry).1
  have low := entry.codeBelow
  change s.pc.toNat ≤ (actionPC s.pc).toNat ∧ (actionPC s.pc).toNat < s.pc.toNat + 108 at inside
  omega

theorem copy_outside {actual : Nat} {s : State} (entry : Entry actual s) :
    ¬(callerCode s).Contains (copyPC s.pc) := by
  intro inside
  have low := entry.codeBelow
  have cpc : (copyPC s.pc).toNat = s.pc.toNat - 10384 := BitVec.toNat_sub_of_le low
  change s.pc.toNat ≤ (copyPC s.pc).toNat ∧ (copyPC s.pc).toNat < s.pc.toNat + 108 at inside
  omega

theorem replay_to {actual : Nat} {s initial : State} (entry : Entry actual s)
    {a b : State} {left right : List Access} {stop : Address}
    (one : Replay s.pc (continuation s) initial left a)
    (two : Replay s.pc (continuation s) initial right b)
    (pcA : a.pc = stop) (pcB : b.pc = stop) (outside : BodyExit s stop) :
    a = b ∧ left = right :=
  replay_unique entry one two (pcA.symm ▸ outside) (pcB.symm ▸ outside)

theorem replay_to_action {actual : Nat} {s t : State} (entry : Entry actual s)
    {trace : List Access} (first : Replay s.pc (continuation s) s trace t) (pc : t.pc = actionPC s.pc) :
    t = actionEntryState s ∧ trace = enterTrace s :=
  replay_to entry first (prepare entry) pc rfl (.inr (action_outside entry))

theorem same_action {actual : Nat} {s a b c d : State} {ab cb : List Access}
    {left right : Discv5.Action.ARM64.Transcript} (action : CheckedAction) (entry : Entry actual s)
    (preA : Replay s.pc (continuation s) s ab a) (atA : a.pc = actionPC s.pc)
    (preC : Replay s.pc (continuation s) s cb c) (atC : c.pc = actionPC s.pc)
    (one : Discv5.Action.ARM64.Completed a b left) (two : Discv5.Action.ARM64.Completed c d right) :
    ab = cb ∧ b = d ∧ left = right := by
  obtain ⟨rfl, leftPrefix⟩ := replay_to_action entry preA atA
  obtain ⟨rfl, rightPrefix⟩ := replay_to_action entry preC atC
  obtain ⟨_, _, _, _, uniq⟩ := action.termination actual (actionEntryState s) (action_caller entry)
  obtain ⟨l, lt⟩ := uniq b left one
  obtain ⟨r, rt⟩ := uniq d right two
  exact ⟨leftPrefix.trans rightPrefix.symm, l.trans r.symm, lt.trans rt.symm⟩

theorem replay_single_unique {base stop : Address} {s a b : State} {left right : List Access}
    (one : Replay base stop s left a) (two : Replay base stop s right b)
    (lengthA : left.length = 1) (lengthB : right.length = 1) :
    a = b ∧ left = right := by
  cases one with
  | done => simp at lengthA
  | next _ _ _ _ fetched tail =>
    cases two with
    | done => simp at lengthB
    | next _ _ _ _ fetched' rest =>
      rw [fetched] at fetched'
      obtain rfl := Option.some.inj fetched'
      cases tail with
      | next => simp at lengthA
      | done =>
        cases rest with
        | next => simp at lengthB
        | done => exact ⟨rfl,rfl⟩

theorem same_copy_entry {actual : Nat} {s a b c : State} {pre body : List Access}
    {trace : Discv5.Action.ARM64.Transcript} (action : CheckedAction) (entry : Entry actual s)
    (start : Replay s.pc (continuation s) s pre a) (atAction : a.pc = actionPC s.pc)
    (acted : Discv5.Action.ARM64.Completed a b trace) (nonzero : b.readReg64 .x0 ≠ 0#64)
    (payloadRun : Replay s.pc (continuation s) b body c) (atCopy : c.pc = copyPC s.pc) :
    c = copyEntryState s b ∧ body = payloadTrace s b ∧ Discv5.Copy.ARM64.Entry c ∧
      Fits s ∧ b.readReg64 .x0 = (actionBytes s).base ∧ Boundary s (lengthStore b).mem := by
  obtain ⟨rfl, _⟩ := replay_to_action entry start atAction
  have valid := action_caller entry
  let u := actionEntryState s
  obtain ⟨pc, live, sp, regs⟩ := action.abi actual u b trace valid acted
  have result := action.reference actual u b trace valid acted
  have p := (action.memorySafety actual u b trace valid acted).2.2
  have perms : ∀ a, b.mem.perm a = s.mem.perm a := by
    intro a
    refine (p a).trans ?_
    change (actionEntryState s).mem.perm a = _
    rw [action_memory]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  have source : b.readReg64 (.gpr 19) = stateAddress s := regs _ (by decide) (by decide) (by decide) (by decide)
  have count : b.readReg64 (.gpr 20) = s.mem.read64 (lengthField s) := regs _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨boundary, projected⟩ := action_result entry result perms
  have fits : Fits s := by
    by_cases fits : Fits s
    · exact fits
    · rw [if_neg fits] at projected
      exact False.elim (nonzero projected.1)
  rw [if_pos fits] at projected
  have linked := copy_boundary entry boundary fits projected.1
  have writable : b.mem.canWrite (b.readReg64 .x0 + 16#64) 8 = true := by
    rw [projected.1]
    exact payload_writable entry boundary fits 16 8 (by have h := (record_length_bounds (cachedLength s)).1; omega)
  have prepared := payload entry (boundary.callerImage entry) (linked.callerImage entry) live pc writable nonzero
  obtain ⟨same, events⟩ := replay_to entry payloadRun prepared atCopy rfl (.inr (copy_outside entry))
  exact ⟨same, events, same.symm ▸ call_copy_entry entry linked fits projected.1 source count live sp, fits, projected.1, linked⟩

theorem completed_unique {actual : Nat} {s t v : State} {trace other : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s)
    (one : Completed s t trace) (two : Completed s v other) : t = v ∧ trace = other := by
  cases one with
  | dropped start atAction _ acted zero payload single _ ending returned =>
    cases two with
    | dropped start' atAction' _ acted' zero' payload' single' _ ending' returned' =>
      obtain ⟨rfl, rfl, rfl⟩ := same_action action entry start atAction start' atAction' acted acted'
      obtain ⟨rfl, rfl⟩ := replay_single_unique payload payload' single single'
      obtain ⟨rfl, rfl⟩ := replay_to entry ending ending' returned returned' (.inl rfl)
      exact ⟨rfl,rfl⟩
    | emitted start' atAction' _ acted' nz _ _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry start atAction start' atAction' acted acted'
      exact False.elim (nz zero)
  | emitted start atAction _ acted nz payload atCopy _ copied ending returned =>
    cases two with
    | dropped start' atAction' _ acted' zero _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry start atAction start' atAction' acted acted'
      exact False.elim (nz zero)
    | emitted start' atAction' _ acted' nz' payload' atCopy' _ copied' ending' returned' =>
      have witness := same_copy_entry action entry start atAction acted nz payload atCopy
      obtain ⟨rfl, rfl, rfl⟩ := same_action action entry start atAction start' atAction' acted acted'
      obtain ⟨rfl, rfl⟩ := replay_to entry payload payload' atCopy atCopy' (.inr (copy_outside entry))
      obtain ⟨_, _, _, _, _, _, uniq, _⟩ := copy.termination _ witness.2.2.1
      obtain ⟨left, traceL⟩ := uniq _ _ copied
      obtain ⟨right, traceR⟩ := uniq _ _ copied'
      have same := left.trans right.symm
      have equalTrace := traceL.trans traceR.symm
      cases same
      cases equalTrace
      obtain ⟨rfl, rfl⟩ := replay_to entry ending ending' returned returned' (.inl rfl)
      exact ⟨rfl,rfl⟩

end Discv5.EmitRecord.ARM64
