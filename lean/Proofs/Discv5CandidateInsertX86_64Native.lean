import Models.Discv5CandidateInsertX86_64Native

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

theorem NativeTrace.append {base stop : Address} {s t u : Cpu} {a b : List Access}
    (first : NativeTrace base stop s a t) (last : NativeTrace base stop t b u) :
    NativeTrace base stop s (a ++ b) u := by
  induction first with
  | done => exact last
  | next running live fetched rest ih => exact .next running live fetched (ih last)

theorem NativeTrace.ofReplay {base stop : Address} {s t : Cpu} {a : List Access}
    (h : Replay base stop s a t) : NativeTrace base stop s a t := by
  induction h with
  | done => exact .done _
  | next live running fetched rest ih =>
    exact .next running live (by simp [nativeFetch, fetched]) ih

theorem NativeTrace.single {base stop : Address} {s : Cpu} {i : Instr}
    (live : s.ms = none) (running : s.rip ≠ stop) (fetched : nativeFetch base s = some i) :
    NativeTrace base stop s [observe s i] (X86.step i s) := by
  exact .next running live fetched (.done _)

theorem NativeTrace.unique {base stop : Address} {s t u : Cpu} {a b : List Access}
    (left : NativeTrace base stop s a t) (right : NativeTrace base stop s b u)
    (leftDone : t.rip = stop) (rightDone : u.rip = stop) : t = u ∧ a = b := by
  induction left generalizing u b with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next running _ _ _ => exact (running leftDone).elim
  | next running live fetched rest ih =>
    cases right with
    | done => exact (running rightDone).elim
    | @next _ _ _ _ _ _ fetched' rest' =>
      rw [fetched] at fetched'
      cases Option.some.inj fetched'
      obtain ⟨rfl, rfl⟩ := ih rest' leftDone rightDone
      exact ⟨rfl, rfl⟩

theorem NativeTrace.progress {base stop : Address} {s t u : Cpu} {trace : List Access} {n : Nat}
    (completed : NativeTrace base stop s trace t) (done : t.rip = stop)
    (candidate : NativeRun base stop s n u) (short : n < trace.length) :
    ∃ v, NativeStep base u v :=
  completed.run.progress candidate done short

theorem NativeTrace.extension {base stop : Address} {s t u : Cpu} {trace : List Access} {n : Nat}
    (completed : NativeTrace base stop s trace t) (done : t.rip = stop)
    (candidate : NativeRun base stop s n u) :
    ∃ k, NativeRun base stop u k t ∧ n + k = trace.length :=
  completed.run.extension candidate done

end Discv5.CandidateInsert.X86_64
