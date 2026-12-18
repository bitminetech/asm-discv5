import Proofs.Discv5DeriveKeysARM64Result

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess BorrowScope)
open Discv5.Hash.ARM64 (ScheduledPath)

variable {layout : LinkLayout}

private theorem path_unique {s t u : State} {link : Address} {tick : Nat}
    {p : Arm64.Program} {g : BorrowScope} {env : BorrowEnvironment g (fun _ => True)}
    {xs ys : List InstructionObservation}
    (one : ScheduledPath p env tick s xs t) (two : ScheduledPath p env tick s ys u)
    (a : t.pc = link) (b : u.pc = link)
    (first : ∀ e ∈ xs, e.pc ≠ link) (second : ∀ e ∈ ys, e.pc ≠ link) :
    xs = ys ∧ t = u := by
  have aligned (i : Nat) (cpu : State) : (env.advance i cpu).pc = cpu.pc :=
    by have eq := congrArg State.pc (env.cpu i cpu); exact eq
  induction one generalizing ys u with
  | nil tick s =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | step => exact (second _ List.mem_cons_self ((aligned tick s).trans a)).elim
  | @step tick s t op rest _ got _ _ _ _ _ ih =>
    cases two with
    | nil => exact (first _ List.mem_cons_self ((aligned tick s).trans b)).elim
    | step _ got' _ _ _ _ tail =>
      cases Option.some.inj (got.symm.trans got')
      obtain ⟨rfl, rfl⟩ := ih tail a b (fun e hit => first e (List.mem_cons_of_mem _ hit))
        (fun e hit => second e (List.mem_cons_of_mem _ hit))
      exact ⟨rfl, rfl⟩

theorem Invocation.complete (c : Invocation layout) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Scheduled env tick trace out ∧ Result layout c.cpu out ∧
      trace.length ≤ limit ∧ ∀ e ∈ trace, CallAccess (scope layout c.cpu) (observedAccessEvent e) := by
  obtain ⟨_, ⟨m⟩⟩ := c.entry.sequence
  obtain ⟨out, run, done, access⟩ := c.realize m env tick
  exact ⟨out, m.events, run, done, m.bound, access⟩

theorem Invocation.every (c : Invocation layout) {env : c.Environment} {tick trace out}
    (run : c.Scheduled env tick trace out) :
    Result layout c.cpu out ∧ trace.length ≤ limit ∧
      ∀ e ∈ trace, CallAccess (scope layout c.cpu) (observedAccessEvent e) := by
  obtain ⟨_, _, path, done⟩ := c.complete env tick
  obtain ⟨rfl, rfl⟩ := path_unique run.1 path.1 run.2.1 path.2.1 run.2.2 path.2.2
  exact done

theorem Invocation.public (a b : Invocation layout) {l : a.Environment} {k : b.Environment}
    {i j left right x y}
    (one : a.Scheduled l i left x) (two : b.Scheduled k j right y) (p : Public a.cpu b.cpu) :
    left = right := by
  obtain ⟨_, ⟨m⟩⟩ := a.entry.sequence
  obtain ⟨_, ⟨n⟩⟩ := b.entry.sequence
  obtain ⟨_, ra, _⟩ := a.realize m l i
  obtain ⟨_, rb, _⟩ := b.realize n k j
  have first := path_unique one.1 ra.1 one.2.1 ra.2.1 one.2.2 ra.2.2
  have second := path_unique two.1 rb.1 two.2.1 rb.2.1 two.2.2 rb.2.2
  exact first.1.trans ((m.events_public n p a.code b.code).trans second.1.symm)

end Discv5.DeriveKeys.ARM64
