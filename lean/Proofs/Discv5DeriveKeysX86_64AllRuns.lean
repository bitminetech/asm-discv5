import Proofs.Discv5DeriveKeysX86_64Result

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (CallAccess)

variable {layout : LinkLayout}

theorem Invocation.complete (c : Invocation layout) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Scheduled env tick trace out ∧ Result layout c.cpu out ∧
      trace.length ≤ limit ∧ ∀ e ∈ trace, CallAccess (scope layout c.cpu) (InstructionObservation.access e) := by
  obtain ⟨_, ⟨m⟩⟩ := c.entry.sequence
  obtain ⟨out, run, done, access⟩ := c.realize m env tick
  exact ⟨out, m.events, run, done, m.bound, access⟩

theorem Invocation.every (c : Invocation layout) {env : c.Environment} {tick trace out}
    (run : c.Scheduled env tick trace out) :
    Result layout c.cpu out ∧ trace.length ≤ limit ∧
      ∀ e ∈ trace, CallAccess (scope layout c.cpu) (InstructionObservation.access e) := by
  obtain ⟨_, _, path, done⟩ := c.complete env tick
  obtain ⟨rfl, rfl⟩ := Schedule.unique c.continuation run.1 path.1 run.2 path.2
  exact done

theorem Invocation.public (a b : Invocation layout) {l : a.Environment} {k : b.Environment}
    {i j left right x y}
    (one : a.Scheduled l i left x) (two : b.Scheduled k j right y) (p : Public a.cpu b.cpu) :
    left = right := by
  obtain ⟨_, ⟨m⟩⟩ := a.entry.sequence
  obtain ⟨_, ⟨n⟩⟩ := b.entry.sequence
  obtain ⟨_, ra, _⟩ := a.realize m l i
  obtain ⟨_, rb, _⟩ := b.realize n k j
  have first := Schedule.unique a.continuation one.1 ra.1 one.2 ra.2
  have second := Schedule.unique b.continuation two.1 rb.1 two.2 rb.2
  exact first.1.trans ((m.events_public n p).trans second.1.symm)

end Discv5.DeriveKeys.X86_64
