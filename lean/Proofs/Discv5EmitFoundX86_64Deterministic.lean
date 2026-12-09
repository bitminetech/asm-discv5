import Proofs.Discv5EmitFoundX86_64Reference

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option maxRecDepth 6500
set_option maxHeartbeats 950000

def BodyExit (s : Cpu) (p : Address) : Prop :=
  p = continuation s ∨ ¬(callerCode s).Contains p

theorem fetch_outside {g : Grants} {actual : Nat} {s u : Cpu} (entry : Entry g actual s)
    (away : ¬(callerCode s).Contains u.rip) : fetch s.rip u = none := by
  unfold fetch
  have invalid : (u.rip - s.rip).toNat ∉ offsets := by
    intro hit
    have inside : ∀ off ∈ offsets, off < 116 := by decide +kernel
    have h := offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (inside _ hit)
    have address : s.rip + BitVec.ofNat 64 (u.rip - s.rip).toNat = u.rip := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact away (address ▸ h)
  rw [if_neg invalid]

theorem replay_unique {g : Grants} {actual : Nat} {s initial : Cpu} (entry : Entry g actual s)
    {a b : Cpu} {left right : List Access}
    (one : Replay s.rip (continuation s) initial left a)
    (two : Replay s.rip (continuation s) initial right b)
    (stoppedA : BodyExit s a.rip) (stoppedB : BodyExit s b.rip) : a = b ∧ left = right := by
  induction one generalizing b right with
  | done current =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next _ internal fetched _ =>
      rcases stoppedA with atReturn | outside
      · exact False.elim (internal atReturn)
      · rw [fetch_outside entry outside] at fetched
        contradiction
  | next live internal fetched tail ih =>
    cases two with
    | done =>
      rcases stoppedB with atReturn | outside
      · exact False.elim (internal atReturn)
      · rw [fetch_outside entry outside] at fetched
        contradiction
    | next _ _ other rest =>
      rw [fetched] at other
      obtain rfl := Option.some.inj other
      obtain ⟨same, events⟩ := ih rest stoppedA stoppedB
      exact ⟨same, congrArg (List.cons _) events⟩

theorem replay_same_length {base stop : Address} {s a b : Cpu} {left right : List Access}
    (one : Replay base stop s left a) (two : Replay base stop s right b) (length : left.length = right.length) :
    a = b ∧ left = right := by
  induction one generalizing b right with
  | done => cases two with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at length
  | next _ _ fetched tail ih =>
    cases two with
    | done => simp at length
    | next _ _ other rest =>
      rw [fetched] at other
      obtain rfl := Option.some.inj other
      have equal : _ = _ := Nat.succ.inj length
      obtain ⟨same, events⟩ := ih rest equal
      exact ⟨same, congrArg (List.cons _) events⟩

theorem replay_to {g : Grants} {actual : Nat} {s initial : Cpu} (entry : Entry g actual s)
    {a b : Cpu} {left right : List Access} {stop : Address}
    (one : Replay s.rip (continuation s) initial left a)
    (two : Replay s.rip (continuation s) initial right b)
    (atA : a.rip = stop) (atB : b.rip = stop) (outside : BodyExit s stop) :
    a = b ∧ left = right :=
  replay_unique entry one two (atA.symm ▸ outside) (atB.symm ▸ outside)

theorem action_outside {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    ¬(callerCode s).Contains (actionPC s.rip) := by
  intro h
  have target := (action_layout entry).1
  have lower := entry.codeBelow
  change s.rip.toNat ≤ (actionPC s.rip).toNat ∧ (actionPC s.rip).toNat < s.rip.toNat + 116 at h
  omega

theorem copy_outside {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    ¬(callerCode s).Contains (copyPC s.rip) := by
  intro h
  have lower := entry.codeBelow
  have target : (copyPC s.rip).toNat = s.rip.toNat - 10192 := BitVec.toNat_sub_of_le lower
  change s.rip.toNat ≤ (copyPC s.rip).toNat ∧ (copyPC s.rip).toNat < s.rip.toNat + 116 at h
  omega

theorem replay_to_action {g : Grants} {actual : Nat} {s a : Cpu} (entry : Entry g actual s)
    {events : List Access} (one : Replay s.rip (continuation s) s events a)
    (atAction : a.rip = actionPC s.rip) : a = actionEntryState s ∧ events = enterTrace s :=
  replay_to entry one (prepare entry) atAction rfl (.inr (action_outside entry))

theorem same_action {g : Grants} {actual : Nat} {s a b c d : Cpu} {ab cb : List Access}
    {left right : Discv5.Action.X86_64.Transcript} (action : CheckedAction) (entry : Entry g actual s)
    (preA : Replay s.rip (continuation s) s ab a) (atA : a.rip = actionPC s.rip)
    (preC : Replay s.rip (continuation s) s cb c) (atC : c.rip = actionPC s.rip)
    (one : Discv5.Action.X86_64.Completed a b left) (two : Discv5.Action.X86_64.Completed c d right) :
    ab = cb ∧ b = d ∧ left = right := by
  obtain ⟨rfl, pre⟩ := replay_to_action entry preA atA
  obtain ⟨rfl, pre'⟩ := replay_to_action entry preC atC
  obtain ⟨_, _, _, _, unique⟩ := action.termination g actual (actionEntryState s) (action_entry entry)
  obtain ⟨l, lt⟩ := unique b left one
  obtain ⟨r, rt⟩ := unique d right two
  exact ⟨pre.trans pre'.symm, l.trans r.symm, lt.trans rt.symm⟩

theorem completed_unique {g : Grants} {actual : Nat} {s t v : Cpu} {trace other : Transcript}
    (action : CheckedAction) (entry : Entry g actual s) (one : Completed s t trace) (two : Completed s v other) :
    t = v ∧ trace = other := by
  cases one with
  | dropped start atAction _ acted zero body len _ ending returned =>
    cases two with
    | dropped start' atAction' _ acted' _ body' len' _ ending' returned' =>
      obtain ⟨rfl, rfl, rfl⟩ := same_action action entry start atAction start' atAction' acted acted'
      obtain ⟨rfl, rfl⟩ := replay_same_length body body' (len.trans len'.symm)
      obtain ⟨rfl, rfl⟩ := replay_to entry ending ending' returned returned' (.inl rfl)
      exact ⟨rfl,rfl⟩
    | emitted start' atAction' _ acted' nonzero _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry start atAction start' atAction' acted acted'
      exact False.elim (nonzero zero)
  | emitted start atAction _ acted nonzero body atCopy _ copied second atCopy2 _ copied2 ending returned =>
    cases two with
    | dropped start' atAction' _ acted' zero _ _ _ _ _ =>
      obtain ⟨_, rfl, _⟩ := same_action action entry start atAction start' atAction' acted acted'
      exact False.elim (nonzero zero)
    | emitted start' atAction' _ acted' _ body' atCopy' _ copied' second' atCopy2' _ copied2' ending' returned' =>
      obtain ⟨rfl, rfl, rfl⟩ := same_action action entry start atAction start' atAction' acted acted'
      obtain ⟨rfl, rfl⟩ := replay_to entry body body' atCopy atCopy' (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := Discv5.Copy.X86_64.Retires.unique copied.1 copied'.1 copied.2 copied'.2
      obtain ⟨rfl, rfl⟩ := replay_to entry second second' atCopy2 atCopy2' (.inr (copy_outside entry))
      obtain ⟨rfl, rfl⟩ := Discv5.Copy.X86_64.Retires.unique copied2.1 copied2'.1 copied2.2 copied2'.2
      obtain ⟨rfl, rfl⟩ := replay_to entry ending ending' returned returned' (.inl rfl)
      exact ⟨rfl,rfl⟩

theorem checked_copy_run {g : Grants} {c w : Cpu} {events : List Discv5.Copy.X86_64.Observation}
    (copy : CheckedCopy) (entry : Discv5.Copy.X86_64.Entry (copyGrants g) c)
    (run : Discv5.Copy.X86_64.Completed c w events) : Copied c w events := by
  obtain ⟨v, expected, done⟩ := invoke_copy copy entry
  obtain ⟨rfl, rfl⟩ := Discv5.Copy.X86_64.Retires.unique run.1 done.completed.1 run.2 done.completed.2
  exact done

end Discv5.EmitFound.X86_64
