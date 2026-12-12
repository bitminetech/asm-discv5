import ImportedProofs.Discv5ChallengeNew.ARM64.Peer

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted local_running_before linear_pc)
open Crypto.ChaCha20.ARM64 (execute)
set_option maxRecDepth 14000
open Discv5.Reseed.ARM64 (ScheduledTrace)

/-- Replaying from the same state fixes every observation shared by the two prefixes. -/
theorem Replay.prefix {base : Word} {s a b : State} {left right : List InstructionObservation}
    (first : Replay base s left a) (second : Replay base s right b)
    (shorter : left.length ≤ right.length) :
    ∃ suffix, right = left ++ suffix ∧ Replay base a suffix b := by
  induction first generalizing right b with
  | nil => exact ⟨right, rfl, second⟩
  | @retire s t op pre allowed live fetched rest ih =>
    cases second with
    | nil => simp at shorter
    | @retire _ _ other post _ _ otherFetch later =>
      have same : op = other := Option.some.inj (fetched.symm.trans otherFetch)
      subst other
      obtain ⟨suffix, words, trail⟩ := ih later (by simpa using shorter)
      exact ⟨suffix, congrArg (List.cons _) words, trail⟩

theorem Replay.unique {base : Word} {s a b : State} {left right : List InstructionObservation}
    (first : Replay base s left a) (second : Replay base s right b)
    (length : left.length = right.length) : left = right ∧ a = b := by
  obtain ⟨suffix, words, trail⟩ := first.prefix second length.le
  have empty : suffix = [] := by
    have measured := congrArg List.length words
    simp only [List.length_append] at measured
    exact List.length_eq_zero_iff.mp (by omega)
  subst suffix
  cases trail
  exact ⟨by simpa using words.symm, rfl⟩

/-- Every prefix length within a fetched execution names a reachable machine state. -/
theorem Replay.take {base : Word} {s t : State} {events : List InstructionObservation}
    (actual : Replay base s events t) (n : Nat) (within : n ≤ events.length) :
    ∃ mid, Replay base s (events.take n) mid ∧ Replay base mid (events.drop n) t := by
  induction actual generalizing n with
  | nil =>
    have zero : n = 0 := by simpa using within
    subst n
    exact ⟨_, .nil _, .nil _⟩
  | @retire s t op tail allowed live fetched rest ih =>
    cases n with
    | zero => exact ⟨s, .nil s, .retire allowed live fetched rest⟩
    | succ n =>
      obtain ⟨mid, head, endRun⟩ := ih n (by simpa using within)
      exact ⟨mid, .retire allowed live fetched head, endRun⟩

/-- A compatible schedule can replay any cut of the serial execution and still
continue from the same protected state. The tick counts every fetched instruction. -/
theorem Replay.schedule_cut {base : Word} {s t actual : State} {events : List InstructionObservation}
    (run : Replay base s events t) (live : t.status = .Running) {grant : BorrowScope}
    (env : BorrowEnvironment grant (fun _ => True))
    (access : ∀ e ∈ events, CallAccess grant (observedAccessEvent e))
    (tick n : Nat) (cut : n ≤ events.length) (cpu : CPUProjection s = CPUProjection actual)
    (mem : SameCellsOn grant.protected s.mem actual.mem) :
    ∃ mid next out,
      Replay base s (events.take n) mid ∧ Replay base mid (events.drop n) t ∧
      ScheduledTrace (program base) env tick actual (events.take n) next ∧
      CPUProjection mid = CPUProjection next ∧
      SameCellsOn grant.protected mid.mem next.mem ∧
      ScheduledTrace (program base) env (tick + n) next (events.drop n) out ∧
      CPUProjection t = CPUProjection out ∧ SameCellsOn grant.protected t.mem out.mem := by
  obtain ⟨mid, head, tail⟩ := run.take n cut
  obtain ⟨next, before, nextCPU, nextMem⟩ := head.schedule (tail.start_live live) env
    (fun e present => access e (List.mem_of_mem_take present)) tick actual cpu mem
  obtain ⟨out, after, outCPU, outMem⟩ := tail.schedule live env
    (fun e present => access e (List.mem_of_mem_drop present)) (tick + n) next nextCPU nextMem
  exact ⟨mid, next, out, head, tail, before, nextCPU, nextMem, after, outCPU, outMem⟩

theorem TraceVerified.no_early_return {s : State} {sha calls} {events}
    (entry : Entry s sha calls) (verified : TraceVerified s sha events) :
    ∀ e ∈ events, e.pc ≠ s.readReg64 .lr := by
  intro e seen atReturn
  exact entry.linkOutside (atReturn ▸ verified.sites e seen)

theorem first_return {s : State} {sha calls} (entry : Entry s sha calls) :
    ∃ t events, CallStages s t events ∧ TraceVerified s sha events ∧
      StepsUntil (program s.pc) (fun v => v.pc = s.readReg64 .lr) s t := by
  obtain ⟨t, trace, stage, verified⟩ := serial_stages entry
  exact ⟨t, trace, stage, verified, stage.path.until (verified.no_early_return entry)⟩

theorem Replay.first_return_state {base stop : Word} {s t u : State} {events : List InstructionObservation}
    (path : Replay base s events t) (final : t.pc = stop)
    (evident : ∀ e ∈ events, e.pc ≠ stop)
    (actual : StepsUntil (program base) (fun v => v.pc = stop) s u)
    (returned : u.pc = stop) : u = t := by
  induction path generalizing u with
  | nil current =>
    cases actual with
    | refl => rfl
    | step before _ _ => exact (before final).elim
  | @retire current finish op trail admitted running fetched suffix ih =>
    have noStop : current.pc ≠ stop := evident _ List.mem_cons_self
    cases actual with
    | refl => exact (noStop returned).elim
    | step _ transition tail =>
      cases transition with
      | exec _ fetched' =>
        cases Option.some.inj (fetched.symm.trans fetched')
        exact ih final (fun e member => evident e (List.mem_cons_of_mem _ member)) tail returned
      | halt_unmapped _ missing _ => simp [fetched] at missing
      | extern _ hooked _ _ => simp [wrapper_unhooked] at hooked
      | extern_fault _ hooked _ => simp [wrapper_unhooked] at hooked

/-- Two traces which reach the same first return cannot differ in length or
in any fetched observation. -/
theorem Replay.first_return_trace {base stop : Word} {s a b : State}
    {left right : List InstructionObservation}
    (l : Replay base s left a) (r : Replay base s right b)
    (la : a.pc = stop) (rb : b.pc = stop)
    (leftBefore : ∀ e ∈ left, e.pc ≠ stop)
    (rightBefore : ∀ e ∈ right, e.pc ≠ stop) :
    left = right ∧ a = b := by
  have bound {x y : State} {before after : List InstructionObservation}
      (p : Replay base s before x) (q : Replay base s after y) (ret : x.pc = stop)
      (avoid : ∀ e ∈ after, e.pc ≠ stop) (le : before.length ≤ after.length) :
      after.length ≤ before.length := by
    obtain ⟨suffix, parts, rest⟩ := p.prefix q le
    cases rest with
    | nil => simp [parts]
    | @retire _ _ op _ _ _ _ _ =>
      exact (avoid _ (parts ▸ List.mem_append_right _ List.mem_cons_self) ret).elim
  apply l.unique r
  rcases Nat.le_total left.length right.length with h | h
  · exact Nat.le_antisymm h (bound l r la rightBefore h)
  · exact Nat.le_antisymm (bound r l rb leftBefore h) h

/-- Arbitrary native instruction cuts preserve the serial protected state and
support resuming the same execution with the correct peer clock. -/
theorem challenge_schedule_cut {s t actual : State} {sha events}
    (stage : CallStages s t events) (verified : TraceVerified s sha events)
    (env : BorrowEnvironment (scope s sha) (fun _ => True))
    (tick n : Nat) (cut : n ≤ events.length) (cpu : CPUProjection s = CPUProjection actual)
    (mem : SameCellsOn (scope s sha).protected s.mem actual.mem) :
    ∃ mid next out,
      Replay s.pc s (events.take n) mid ∧ Replay s.pc mid (events.drop n) t ∧
      ScheduledTrace (program s.pc) env tick actual (events.take n) next ∧
      CPUProjection mid = CPUProjection next ∧
      SameCellsOn (scope s sha).protected mid.mem next.mem ∧
      ScheduledTrace (program s.pc) env (tick + n) next (events.drop n) out ∧
      CPUProjection t = CPUProjection out ∧ SameCellsOn (scope s sha).protected t.mem out.mem :=
  stage.path.schedule_cut stage.running env verified.access tick n cut cpu mem

end Discv5.ChallengeNew.ARM64
