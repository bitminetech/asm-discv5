import Equal.Discv5ZeroX86_64
import Proofs.Discv5ActionX86_64Reference
import Proofs.Discv5ActionX86_64Safety
import Proofs.Discv5ActionX86_64Public

open Discv5.Action.X86_64

private theorem closed {g extent s t trace} (entry : Entry g extent s) (ran : Completed s t trace) :
    t = returned s (epilogueStart s) ∧ trace = canonicalTrace s :=
  Completed.unique entry ran (canonical_run X86_64.discv5_zero.equal entry).1

theorem X86_64.discv5_action.equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro g extent s t trace entry ran
    rw [(closed entry ran).1]
    exact specified_result X86_64.discv5_zero.equal entry
  abi := by
    intro g extent s t trace entry ran
    rw [(closed entry ran).1]
    exact returned_abi entry X86_64.discv5_zero.equal
  memorySafety := by
    intro g extent s t trace entry ran
    rw [(closed entry ran).2]
    exact whole_granted X86_64.discv5_zero.equal entry
  termination := by
    intro g extent s entry
    exact ⟨returned s (epilogueStart s), canonicalTrace s,
      (canonical_run X86_64.discv5_zero.equal entry).1, trace_bound s,
      fun _ _ ran => closed entry ran⟩
  concurrency := by
    constructor
    · intro g extent s t trace entry ran a touched
      rw [(closed entry ran).2] at touched
      obtain ⟨body, calls⟩ := whole_granted X86_64.discv5_zero.equal entry
      exact footprint_protected body calls a touched
    · intro g ga extent extenta s u t trace entry other same _ _ ran
      have traceEq := (closed entry ran).2.trans (public_trace same)
      exact ⟨returned u (epilogueStart u), traceEq.symm ▸ (canonical_run X86_64.discv5_zero.equal other).1,
        specified_result X86_64.discv5_zero.equal other⟩
  publicTrace := by
    intro ga gb ea eb s u t v trace other entry second same left right
    exact (closed entry left).2.trans ((public_trace same).trans (closed second right).2.symm)
  disclosure := by
    intro ga gb ea eb s u t v trace other entry second same left right
    have first := closed entry left
    have last := closed second right
    exact ⟨first.2.trans ((public_trace same).trans last.2.symm), by
      rw [first.1, last.1]
      exact return_value_public same⟩
  timing := by
    intro body child ga gb ea eb s u t v trace other entry second same left right
    exact congrArg (PublicCost body child) ((closed entry left).2.trans ((public_trace same).trans (closed second right).2.symm))
  effects := by
    intro ga extent s t trace entry ran
    rw [(closed entry ran).1]
    exact returned_effects entry X86_64.discv5_zero.equal
