import Models.Discv5EmitFoundX86_64

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

/-- The linked code's single deterministic fetch, reading its concrete bytes. -/
def nativeFetch (base : Address) (s : Cpu) : Option Instr :=
  (fetch base s).orElse fun _ =>
  (Discv5.Action.X86_64.fetch (actionPC base) s).orElse fun _ =>
  (Discv5.Zero.X86_64.fetch (zeroPC base) s).orElse fun _ =>
  Discv5.Copy.X86_64.fetch (copyPC base) s

inductive NativeStep (base : Address) : Cpu → Cpu → Prop where
  | step {s : Cpu} (i : Instr) (live : s.ms = none) (fetched : nativeFetch base s = some i) :
      NativeStep base s (X86.step i s)

theorem NativeStep.deterministic {base : Address} {s a b : Cpu}
    (left : NativeStep base s a) (right : NativeStep base s b) : a = b := by
  cases left with
  | step i _ fetched =>
    cases right with
    | step j _ fetched' =>
      rw [fetched] at fetched'
      obtain rfl := Option.some.inj fetched'
      rfl

inductive NativeRun (base stop : Address) : Cpu → Nat → Cpu → Prop where
  | done (s : Cpu) : NativeRun base stop s 0 s
  | next {s t u : Cpu} {n : Nat} (running : s.rip ≠ stop)
      (step : NativeStep base s t) (rest : NativeRun base stop t n u) : NativeRun base stop s (n+1) u

theorem NativeRun.append {base stop : Address} {s t u : Cpu} {n m : Nat}
    (a : NativeRun base stop s n t) (b : NativeRun base stop t m u) : NativeRun base stop s (n+m) u := by
  induction a with
  | done => simpa using b
  | next away step tail ih => simpa [Nat.succ_add] using NativeRun.next away step (ih b)

theorem NativeRun.extension {base stop : Address} {s t u : Cpu} {n m : Nat}
    (full : NativeRun base stop s n t) (candidate : NativeRun base stop s m u) (finished : t.rip = stop) :
    ∃ k, NativeRun base stop u k t ∧ m + k = n := by
  induction full generalizing m u with
  | done =>
    cases candidate with
    | done => exact ⟨0, .done _, rfl⟩
    | next running _ _ => exact (running finished).elim
  | next running step rest ih =>
    cases candidate with
    | done => exact ⟨_, .next running step rest, by simp⟩
    | next _ step' tail =>
      have eq := step.deterministic step'
      cases eq
      obtain ⟨k, following, count⟩ := ih tail finished
      exact ⟨k, following, by omega⟩

theorem NativeRun.progress {base stop : Address} {s t u : Cpu} {n m : Nat}
    (full : NativeRun base stop s n t) (candidate : NativeRun base stop s m u)
    (finished : t.rip = stop) (short : m < n) : ∃ v, NativeStep base u v := by
  obtain ⟨k, remaining, count⟩ := full.extension candidate finished
  cases remaining with
  | done => omega
  | next _ step _ => exact ⟨_, step⟩

end Discv5.EmitFound.X86_64
