import Equal.Discv5ZeroRISCV64
import Proofs.Discv5ActionRISCV64Contract

open Discv5.Action.RISCV64

private theorem proof {p extent s base t trace} (entry : Entry p extent s base) (run : Completed base s t trace) :
    trace = canonicalTrace p s base ∧ Post p base s t :=
  completed_facts RISCV64.discv5_zero.equal entry run

theorem RISCV64.discv5_action.equal : Discv5.Baseline.Equal requirements where
  reference := fun _ _ _ _ _ _ entry run => (proof entry run).2.result
  abi := by
    intro p extent s base t trace entry run
    have state := (proof entry run).2
    exact ⟨state.returnPC, state.stack, state.saved, state.ambient⟩
  memorySafety := by
    intro p extent s base t trace entry run
    obtain ⟨rfl, state⟩ := proof entry run
    exact ⟨state.body, state.child, state.ram⟩
  termination := by
    intro p extent s base entry
    obtain ⟨t, run, _⟩ := canonical RISCV64.discv5_zero.equal entry
    exact ⟨t, canonicalTrace p s base, run, trace_length p s base, fun _ _ other => Completed.unique entry other run⟩
  concurrency := by
    constructor
    · intro p extent s base t trace entry run phys seen
      obtain ⟨rfl, state⟩ := proof entry run
      exact footprint state.body state.child phys seen
    · intro p q e f s u base t trace entry other same _ _ run
      obtain ⟨v, ran, facts⟩ := canonical RISCV64.discv5_zero.equal other
      have traces := (proof entry run).1.trans (canonical_public same)
      exact ⟨v, traces.symm ▸ ran, facts.result⟩
  publicTrace := by
    intro p q e f s u base t v trace other entry second same l r
    exact (proof entry l).1.trans ((canonical_public same).trans (proof second r).1.symm)
  disclosure := by
    intro p q e f s u base t v trace other entry second same l r
    obtain ⟨a, x⟩ := proof entry l
    obtain ⟨b, y⟩ := proof second r
    exact ⟨a.trans ((canonical_public same).trans b.symm),
      x.pointer.trans ((congrArg some (pointer_public same)).trans y.pointer.symm)⟩
  timing := by
    intro body child p q e f s u base t v trace other entry second same l r
    exact congrArg (cost body child) ((proof entry l).1.trans ((canonical_public same).trans (proof second r).1.symm))
  effects := fun _ _ _ _ _ _ entry run => (proof entry run).2.ambient
