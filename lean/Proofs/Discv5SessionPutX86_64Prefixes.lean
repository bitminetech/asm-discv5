import Proofs.Discv5SessionPutX86_64Classified
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option linter.unnecessarySimpa false

theorem Replay.prefix_replay {base stop : Address} {s u t : Cpu} {part all : List Access}
    (partRun : Replay base stop s part u) (complete : Replay base stop s all t)
    (shorter : part.length ≤ all.length) :
    ∃ suffix, all = part ++ suffix ∧ Replay base stop u suffix t := by
  induction partRun generalizing t all with
  | done s =>
    exact ⟨all, by simp, complete⟩
  | @next state u i part live away fetched rest ih =>
    cases complete with
    | done => simp at shorter
    | @next _ t j tail live' away' fetched' rest' =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetched')
      subst j
      have bound : part.length ≤ tail.length := by simpa using shorter
      obtain ⟨suffix, split, runs⟩ := ih rest' bound
      exact ⟨suffix, by simpa [split], runs⟩


theorem Replay.stopped {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (atStop : s.rip = stop) : events = [] ∧ t = s := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | next _ away _ _ => exact False.elim (away atStop)

theorem Replay.bounded_by_finished {base stop : Address} {s u t : Cpu} {part all : List Access}
    (partRun : Replay base stop s part u) (complete : Replay base stop s all t)
    (atStop : t.rip = stop) : part.length ≤ all.length := by
  by_cases h : part.length ≤ all.length
  · exact h
  · have longer : all.length ≤ part.length := by omega
    obtain ⟨suffix, split, rest⟩ := complete.prefix_replay partRun longer
    have empty := (rest.stopped atStop).1
    rw [empty] at split
    simp only [List.append_nil] at split
    have sizes := congrArg List.length split
    omega

theorem Replay.progress_at {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) :
    ∀ n ≤ events.length, ∃ u,
      Replay base stop s (events.take n) u ∧ Replay base stop u (events.drop n) t := by
  intro n bound
  induction run generalizing n with
  | done s =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨s, .done _, .done _⟩
  | @next u t i tail live away fetched rest ih =>
    cases n with
    | zero => exact ⟨u, .done _, by simpa using Replay.next live away fetched rest⟩
    | succ n =>
      have small : n ≤ tail.length := by simpa using bound
      obtain ⟨mid, before, after⟩ := ih n small
      exact ⟨mid, by simpa using Replay.next live away fetched before, by simpa using after⟩


theorem entry_prefix_progress {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 64 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      Discv5.SessionPut.ExpectedX86_64.SlotEffect s t ∧
      Discv5.SessionPut.ExpectedX86_64.Frame s t ∧
      (∀ u partialEvents, Replay s.rip stop s partialEvents u →
        partialEvents.length ≤ events.length ∧
        ∃ suffix, events = partialEvents ++ suffix ∧ Replay s.rip stop u suffix t) := by
  obtain ⟨t, events, run, pc, effect, frame, sp, r15, r14, r13, r12, rbp, rbx, live, ret⟩ :=
    entry_slot_frame_gprs p source clock keys regions lower upper
  refine ⟨t, events, run, pc, effect, frame, ?_⟩
  intro u partialEvents partialRun
  have bound := partialRun.bounded_by_finished run pc
  exact ⟨bound, partialRun.prefix_replay run bound⟩

end Discv5.SessionPut.X86_64
