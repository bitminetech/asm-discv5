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

end Discv5.ChallengeNew.ARM64
