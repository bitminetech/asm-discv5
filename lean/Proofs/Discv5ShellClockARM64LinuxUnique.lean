import Proofs.Discv5ShellClockARM64LinuxOutput

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem Replay.compare {base stop : Address} {reply : RandomReply} {s t u : State}
    {xs ys : List Observation} (left : Replay base stop reply s xs t) (right : Replay base stop reply s ys u) :
    (∃ rest, ys = xs ++ rest ∧ Replay base stop reply t rest u) ∨
      (∃ rest, xs = ys ++ rest ∧ Replay base stop reply u rest t) := by
  induction left generalizing ys u with
  | done => exact Or.inl ⟨ys, rfl, right⟩
  | next site live inside pos fetch tail ih =>
    cases right with
    | done => exact Or.inr ⟨_, rfl, .next site live inside pos fetch tail⟩
    | next site' live' inside' pos' fetch' tail' =>
      rw [fetch] at fetch'
      obtain rfl := Option.some.inj fetch'
      rcases ih tail' with ⟨rest, equal, run⟩ | ⟨rest, equal, run⟩
      · exact Or.inl ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩
      · exact Or.inr ⟨rest, by simp only [List.cons_append]; rw [equal], run⟩

theorem child_away {s : State} (entry : Entry s) (site : Fin 24) : childBase s.pc ≠ sitePC s.pc site.val := by
  intro eq
  have low : (childBase s.pc).toNat = s.pc.toNat - 80 := by
    unfold childBase
    rw [BitVec.toNat_sub_of_le (by change 80 ≤ s.pc.toNat; exact entry.codeRoom)]
    rfl
  have high : (sitePC s.pc site.val).toNat = s.pc.toNat + 4 * site.val := by
    unfold sitePC
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := site.isLt
    have valid := entry.codeValid
    change s.pc.toNat + 96 ≤ 2^64 at valid
    rw [Nat.mod_eq_of_lt (by omega : 4 * site.val < 2^64), Nat.mod_eq_of_lt (by omega : s.pc.toNat + 4 * site.val < 2^64)]
  have same := congrArg BitVec.toNat eq
  rw [low, high] at same
  have room := entry.codeRoom
  omega

theorem Replay.at_child {s t u : State} (entry : Entry s) {reply : RandomReply} {events : List Observation}
    (pc : t.pc = childBase s.pc) (run : Replay s.pc (continuation s) reply t events u) : events = [] ∧ u = t := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | next site _ _ atSite _ _ => exact False.elim ((child_away entry site) (pc.symm.trans atSite))

theorem Replay.at_stop {base stop : Address} {reply : RandomReply} {s t : State} {events : List Observation}
    (pc : s.pc = stop) (run : Replay base stop reply s events t) : events = [] ∧ t = s := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | next _ _ inside _ _ _ => exact False.elim (inside pc)

theorem Replay.unique_child {s a b c : State} (entry : Entry s) {reply : RandomReply} {xs ys : List Observation}
    (left : Replay s.pc (continuation s) reply a xs b) (right : Replay s.pc (continuation s) reply a ys c)
    (bPC : b.pc = childBase s.pc) (cPC : c.pc = childBase s.pc) : b = c ∧ xs = ys := by
  rcases left.compare right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_child entry cPC
    exact ⟨rfl, by simpa using equal⟩

theorem Replay.unique_stop {base stop : Address} {reply : RandomReply} {a b c : State} {xs ys : List Observation}
    (left : Replay base stop reply a xs b) (right : Replay base stop reply a ys c)
    (bPC : b.pc = stop) (cPC : c.pc = stop) : b = c ∧ xs = ys := by
  rcases left.compare right with ⟨rest, equal, tail⟩ | ⟨rest, equal, tail⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop bPC
    exact ⟨rfl, by simpa using equal.symm⟩
  · obtain ⟨rfl, rfl⟩ := tail.at_stop cPC
    exact ⟨rfl, by simpa using equal⟩

theorem Completed.unique {s t u : State} (entry : Entry s)
    {clock : Discv5.ShellNow.ARM64.Linux.Completion} {reply : RandomReply} {trace other : Transcript}
    (left : Completed s clock reply t trace) (right : Completed s clock reply u other) :
    t = u ∧ trace = other := by
  cases left with
  | returned before aPC aLink clockRun after endPC =>
    cases right with
    | returned before' aPC' aLink' clockRun' after' endPC' =>
      obtain ⟨rfl, rfl⟩ := before.unique_child entry before' aPC aPC'
      obtain ⟨rfl, rfl⟩ := clockRun.unique clockRun'
      obtain ⟨rfl, rfl⟩ := after.unique_stop after' endPC endPC'
      exact ⟨rfl, rfl⟩

theorem reference_all (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (reply : RandomReply) {trace : Transcript} (run : Completed s clock reply t trace) :
    Result s t clock.reply reply ∧ t.pc = continuation s ∧ t.sp = s.sp := by
  obtain ⟨expected, events, canonical, result, pc, sp, _⟩ := reference_exists callee entry clock reply
  obtain ⟨rfl, rfl⟩ := run.unique entry canonical
  exact ⟨result, pc, sp⟩

theorem termination (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion) (reply : RandomReply) :
    ∃ t trace, Completed s clock reply t trace ∧ trace.length ≤ 41 ∧
      ∀ u other, Completed s clock reply u other → t = u ∧ trace = other := by
  obtain ⟨t, trace, run, _, _, _, bound⟩ := reference_exists callee entry clock reply
  exact ⟨t, trace, run, bound, fun _ _ other => run.unique entry other⟩

theorem Completed.clock_trace {s t : State} (entry : Entry s)
    {clock : Discv5.ShellNow.ARM64.Linux.Completion} {reply : RandomReply} {trace : Transcript}
    (run : Completed s clock reply t trace) :
    trace.clock = Discv5.ShellNow.ARM64.Linux.trace clock (childEntry s) := by
  cases run with
  | returned before aPC aLink childRun after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry reply) aPC (child_pc s)
    have canonical := Discv5.ShellNow.ARM64.Linux.execute clock (checked_child_entry entry)
    rw [Discv5.ShellNow.ARM64.Linux.continuation, child_link] at canonical
    exact (childRun.unique canonical).2

def canonicalTrace (s : State) (clock : Discv5.ShellNow.ARM64.Linux.Completion) (reply : RandomReply) : Transcript :=
  ⟨prefixTrace s, Discv5.ShellNow.ARM64.Linux.trace clock (childEntry s),
    if Discv5.ShellNow.reference clock.reply = 0#64 then exitTrace s
      else randomTrace s reply ++ statusTrace s reply ++ returnTrace s⟩

theorem trace_all (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (reply : RandomReply) {trace : Transcript} (run : Completed s clock reply t trace) :
    trace = canonicalTrace s clock reply := by
  have clockEq := run.clock_trace entry
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · obtain ⟨child, events, canonTrace, done, abi, result, canonical, _, _, _, _, before, after, _⟩ := clock_zero_run callee entry clock reply zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    cases trace
    simp_all [canonicalTrace]
  · obtain ⟨child, events, actual, _, _, _, canonical, _, _, _, _, _, before, childTrace, after⟩ :=
      positive_run callee entry clock reply zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    cases trace
    simp_all [canonicalTrace]

end Discv5.ShellClock.ARM64.Linux
