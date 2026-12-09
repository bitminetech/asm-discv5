import Proofs.Discv5ShellClockARM64WindowsRun

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem caller_site {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (i : Fin 23) :
    (code s).Contains (sitePC s.pc i.val) := by
  apply Discv5.Bucket.ARM64.offset_in entry.codeValid
  change 4 * i.val < 92
  have := i.isLt
  omega

theorem import_site {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (i : Fin 3) :
    (importCode s).Contains (sitePC (importPC s.pc) i.val) := by
  apply Discv5.Bucket.ARM64.offset_in entry.importValid
  change 4 * i.val < 12
  have := i.isLt
  omega

theorem caller_import_distinct {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    (i : Fin 23) (j : Fin 3) : sitePC s.pc i.val ≠ sitePC (importPC s.pc) j.val := by
  intro eq
  exact entry.callerImportApart _ (caller_site entry i) (eq ▸ import_site entry j)

theorem caller_api_distinct {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    (i : Fin 23) : sitePC s.pc i.val ≠ rngAPI := by
  intro eq
  apply entry.rngOutside.1
  rw [← eq]
  exact caller_site entry i

theorem import_api_distinct {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    (i : Fin 3) : sitePC (importPC s.pc) i.val ≠ rngAPI := by
  intro eq
  apply entry.rngOutside.2.2
  rw [← eq]
  exact import_site entry i

theorem Replay.compare {clockAPI rngAPI : Address} {initial s t u : State} (entry : Entry clockAPI rngAPI initial)
    {reply : RandomCompletion} {xs ys : List Observation}
    (left : Replay initial.pc (continuation initial) rngAPI (destination initial) reply s xs t)
    (right : Replay initial.pc (continuation initial) rngAPI (destination initial) reply s ys u) :
    (∃ rest, ys = xs ++ rest ∧ Replay initial.pc (continuation initial) rngAPI (destination initial) reply t rest u) ∨
      (∃ rest, xs = ys ++ rest ∧ Replay initial.pc (continuation initial) rngAPI (destination initial) reply u rest t) := by
  induction left generalizing ys u with
  | done => exact Or.inl ⟨ys, rfl, right⟩
  | ordinary site live inside pos fetch tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .ordinary site live inside pos fetch tail⟩
    | ordinary site' _ _ _ fetch' tail' =>
      rw [fetch] at fetch'
      obtain rfl := Option.some.inj fetch'
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
    | thunk site' _ _ pos' _ _ => exact False.elim (caller_import_distinct entry site site' (pos.symm.trans pos'))
    | boundary _ _ atAPI _ _ _ => exact False.elim (caller_api_distinct entry site (pos.symm.trans atAPI))
  | thunk site live inside pos fetch tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .thunk site live inside pos fetch tail⟩
    | ordinary site' _ _ pos' _ _ => exact False.elim (caller_import_distinct entry site' site (pos'.symm.trans pos))
    | thunk site' _ _ _ fetch' tail' =>
      rw [fetch] at fetch'
      obtain rfl := Option.some.inj fetch'
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
    | boundary _ _ atAPI _ _ _ => exact False.elim (import_api_distinct entry site (pos.symm.trans atAPI))
  | boundary live inside atAPI ret args tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .boundary live inside atAPI ret args tail⟩
    | ordinary site' _ _ pos' _ _ => exact False.elim (caller_api_distinct entry site' (pos'.symm.trans atAPI))
    | thunk site' _ _ pos' _ _ => exact False.elim (import_api_distinct entry site' (pos'.symm.trans atAPI))
    | boundary _ _ _ _ _ tail' =>
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
theorem child_away {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (site : Fin 23) :
    childBase s.pc ≠ sitePC s.pc site.val := by
  intro eq
  have low : (childBase s.pc).toNat = s.pc.toNat - 48 := by
    unfold childBase
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ s.pc.toNat; exact entry.codeRoom)]
    rfl
  have high : (sitePC s.pc site.val).toNat = s.pc.toNat + 4 * site.val := by
    unfold sitePC
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := site.isLt
    have valid := entry.codeValid
    change s.pc.toNat + 92 ≤ 2^64 at valid
    rw [Nat.mod_eq_of_lt (by omega : 4 * site.val < 2^64), Nat.mod_eq_of_lt (by omega : s.pc.toNat + 4 * site.val < 2^64)]
  have same := congrArg BitVec.toNat eq
  rw [low, high] at same
  have room := entry.codeRoom
  omega

theorem child_member {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) :
    (childCode s).Contains (childBase s.pc) := by
  have inside := Discv5.Bucket.ARM64.offset_in entry.childValid (show 0 < (childCode s).size by change 0 < 44; decide)
  simpa using inside

theorem Replay.at_child {clockAPI rngAPI : Address} {s t u : State} (entry : Entry clockAPI rngAPI s)
    {reply : RandomCompletion} {events : List Observation}
    (pc : t.pc = childBase s.pc)
    (run : Replay s.pc (continuation s) rngAPI (destination s) reply t events u) : events = [] ∧ u = t := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | ordinary site _ _ atSite _ _ => exact False.elim ((child_away entry site) (pc.symm.trans atSite))
  | thunk site _ _ atSite _ _ =>
    have hit : (importCode s).Contains (childBase s.pc) := by rw [← pc, atSite]; exact import_site entry site
    exact False.elim (entry.childImportApart _ (child_member entry) hit)
  | boundary _ _ atAPI _ _ _ =>
    have eq : childBase s.pc = rngAPI := pc.symm.trans atAPI
    have hit := child_member entry
    rw [eq] at hit
    exact False.elim (entry.rngOutside.2.1 hit)

theorem Replay.at_stop {base stop api dest : Address} {reply : RandomCompletion} {s t : State} {events : List Observation}
    (pc : s.pc = stop) (run : Replay base stop api dest reply s events t) : events = [] ∧ t = s := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | ordinary _ _ inside _ _ _ => exact False.elim (inside pc)
  | thunk _ _ inside _ _ _ => exact False.elim (inside pc)
  | boundary _ inside _ _ _ _ => exact False.elim (inside pc)

theorem Replay.unique_child {clockAPI rngAPI : Address} {s a b c : State} (entry : Entry clockAPI rngAPI s)
    {reply : RandomCompletion} {xs ys : List Observation}
    (left : Replay s.pc (continuation s) rngAPI (destination s) reply a xs b)
    (right : Replay s.pc (continuation s) rngAPI (destination s) reply a ys c)
    (bPC : b.pc = childBase s.pc) (cPC : c.pc = childBase s.pc) : b = c ∧ xs = ys := by
  rcases left.compare entry right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry cPC
    exact ⟨rfl, by simpa using equal⟩

theorem Replay.unique_stop {clockAPI rngAPI : Address} {s a b c : State} (entry : Entry clockAPI rngAPI s)
    {reply : RandomCompletion} {xs ys : List Observation}
    (left : Replay s.pc (continuation s) rngAPI (destination s) reply a xs b)
    (right : Replay s.pc (continuation s) rngAPI (destination s) reply a ys c)
    (bPC : b.pc = continuation s) (cPC : c.pc = continuation s) : b = c ∧ xs = ys := by
  rcases left.compare entry right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop cPC
    exact ⟨rfl, by simpa using equal⟩

theorem Completed.unique {clockAPI rngAPI : Address} {s t u : State} (entry : Entry clockAPI rngAPI s)
    {clock : Discv5.ShellNow.ARM64.System.Completion} {reply : RandomCompletion} {trace other : Transcript}
    (left : Completed s clockAPI rngAPI clock reply t trace) (right : Completed s clockAPI rngAPI clock reply u other) :
    t = u ∧ trace = other := by
  cases left with
  | returned before aPC clockRun after endPC =>
    cases right with
    | returned before' aPC' clockRun' after' endPC' =>
      obtain ⟨rfl, rfl⟩ := before.unique_child entry before' aPC aPC'
      obtain ⟨rfl, rfl⟩ := clockRun.unique clockRun'
      obtain ⟨rfl, rfl⟩ := after.unique_stop entry after' endPC endPC'
      exact ⟨rfl, rfl⟩

end Discv5.ShellClock.ARM64.Windows
