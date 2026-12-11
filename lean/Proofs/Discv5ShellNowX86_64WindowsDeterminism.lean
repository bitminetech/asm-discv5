import Proofs.Discv5ShellNowX86_64WindowsDecode
import Proofs.Discv5ShellNowX86_64WindowsRun

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem Replay.unique {api stop : Val} {c : Completion} {s a b : Cpu}
    {xs ys : List Observation} (first : Replay api stop c s xs a)
    (second : Replay api stop c s ys b) (endA : a.rip = stop) (endB : b.rip = stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done state =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | instruction i live running outside fetched retired tail => exact False.elim (running endA)
    | clock live atAPI running outputPtr tail => exact False.elim (running endA)
  | instruction i live running outside fetched retired tail ih =>
    cases second with
    | done => exact False.elim (running endB)
    | instruction j live' running' outside' fetched' retired' tail' =>
      have same : i = j := fetch_decode_unique _ _ _ fetched fetched'
      subst j
      have eq := retired.symm.trans retired'
      cases eq
      obtain ⟨state, trace⟩ := ih tail' endA endB
      exact ⟨state, congrArg _ trace⟩
    | clock live' atAPI running' outputPtr' tail' => exact False.elim (outside atAPI)
  | clock live atAPI running outputPtr tail ih =>
    cases second with
    | done => exact False.elim (running endB)
    | instruction j live' running' outside' fetched' retired' tail' => exact False.elim (outside' atAPI)
    | clock live' atAPI' running' outputPtr' tail' =>
      obtain ⟨state, trace⟩ := ih tail' endA endB
      exact ⟨state, congrArg _ trace⟩


theorem Replay.prefix_length {api stop : Val} {c : Completion} {s a b : Cpu}
    {xs ys : List Observation} (first : Replay api stop c s xs a)
    (second : Replay api stop c s ys b) (endA : a.rip = stop) : ys.length ≤ xs.length := by
  induction first generalizing b ys with
  | done state =>
    cases second with
    | done => simp
    | instruction i live running outside fetched retired tail => exact False.elim (running endA)
    | clock live atAPI running outputPtr tail => exact False.elim (running endA)
  | instruction i live running outside fetched retired tail ih =>
    cases second with
    | done => simp
    | instruction j live' running' outside' fetched' retired' tail' =>
      have same : i = j := fetch_decode_unique _ _ _ fetched fetched'
      subst j
      have eq := retired.symm.trans retired'
      cases eq
      simpa using ih tail' endA
    | clock live' atAPI running' outputPtr' tail' => exact False.elim (outside atAPI)
  | clock live atAPI running outputPtr tail ih =>
    cases second with
    | done => simp
    | instruction j live' running' outside' fetched' retired' tail' => exact False.elim (outside' atAPI)
    | clock live' atAPI' running' outputPtr' tail' => simpa using ih tail' endA

theorem finished_unique {g : Grants} {api : Val} {s t : Cpu} {trace : List Observation}
    (e : Entry g api s) (c : Completion) (done : Finished api c s t trace) :
    t = finished api c s ∧ trace = runTrace api c s := by
  exact Replay.unique done.1 (replay e c) done.2 (run_finished e c).1.2

theorem run_bound {g : Grants} {api : Val} {s mid : Cpu} {trace : List Observation}
    (e : Entry g api s) (c : Completion) (run : Replay api (continuation s) c s trace mid) :
    trace.length ≤ 11 := by
  have bound := Replay.prefix_length (replay e c) run (run_finished e c).1.2
  simpa [runTrace] using bound

end Discv5.ShellNow.X86_64.Windows
