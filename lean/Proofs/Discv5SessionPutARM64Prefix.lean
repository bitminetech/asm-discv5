import Models.Discv5SessionPutARM64
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem replay_shorter_progress {base stop : Address} {s t u : State} {short full : List Access}
    (shortRun : Replay base stop s short t) (complete : Replay base stop s full u)
    (shorter : short.length < full.length) :
    ∃ i, t.status = .Running ∧ t.pc ≠ stop ∧ (program base).fetchMem t.mem t.pc = some i := by
  induction shortRun generalizing full u with
  | done s =>
    cases complete with
    | done => simp at shorter
    | next running outside fetched rest => exact ⟨_,running,outside,fetched⟩
  | @next s t i trace running outside fetched rest ih =>
    cases complete with
    | done => simp at shorter
    | @next _ u j more _ _ fetched2 rest2 =>
      have same : i = j := by rw [fetched] at fetched2; exact Option.some.inj fetched2
      subst j
      apply ih rest2
      simpa using shorter

theorem replay_bounded_by_stop {base stop : Address} {s t u : State} {short full : List Access}
    (shortRun : Replay base stop s short t) (complete : Replay base stop s full u) (atStop : u.pc = stop) :
    short.length ≤ full.length := by
  by_cases h : short.length ≤ full.length
  · exact h
  · have shorter : full.length < short.length := by omega
    obtain ⟨_,_,outside,_⟩ := replay_shorter_progress complete shortRun shorter
    exact False.elim (outside atStop)

theorem replay_same_length {base stop : Address} {s t u : State} {xs ys : List Access}
    (a : Replay base stop s xs t) (b : Replay base stop s ys u) (same : xs.length = ys.length) :
    t = u ∧ xs = ys := by
  induction a generalizing ys u with
  | done s =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ _ _ _ => simp at same
  | @next s t i trace running outside fetched rest ih =>
    cases b with
    | done => simp at same
    | @next _ u j more _ _ fetched2 rest2 =>
      have eq : i = j := by rw [fetched] at fetched2; exact Option.some.inj fetched2
      subst j
      have len : trace.length = more.length := by simpa using same
      obtain ⟨rfl,rfl⟩ := ih rest2 len
      exact ⟨rfl,rfl⟩
end Discv5.SessionPut.ARM64
