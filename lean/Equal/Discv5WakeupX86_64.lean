import Proofs.Discv5WakeupX86_64Contract
import Equal.Discv5ActionX86_64

namespace X86_64.discv5_wakeup

open Discv5.Wakeup.X86_64

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro g extent s t trace entry completed
    obtain ⟨run⟩ := run_for X86_64.discv5_action.equal entry completed
    exact run_result entry run
  abi := by
    intro g extent s t trace entry completed
    obtain ⟨run⟩ := run_for X86_64.discv5_action.equal entry completed
    exact ⟨run.running, run.returnPC, run.returnSP, run.nonvolatile⟩
  memorySafety := by
    intro g extent s t trace entry completed
    obtain ⟨run⟩ := run_for X86_64.discv5_action.equal entry completed
    exact safe_run X86_64.discv5_action.equal entry run
  termination := by
    intro g extent s entry
    obtain ⟨t, trace, ⟨run⟩⟩ := complete_exists X86_64.discv5_action.equal entry
    exact ⟨t, trace, run.completed, trace_length run, first_return entry run,
      fun u events alt => completed_unique X86_64.discv5_action.equal entry alt run.completed⟩
  concurrency := by
    intro g extent s t trace writes entry completed peers p hit member
    obtain ⟨run⟩ := run_for X86_64.discv5_action.equal entry completed
    exact peers p member (protected_footprint X86_64.discv5_action.equal entry run hit)
  publicTrace := by
    intro g h e f s u t v trace other left right same first second
    obtain ⟨one⟩ := run_for X86_64.discv5_action.equal left first
    obtain ⟨two⟩ := run_for X86_64.discv5_action.equal right second
    exact (run_public X86_64.discv5_action.equal left right same one two).1
  disclosure := by
    intro g h e f s u t v trace other left right same advertised first second
    obtain ⟨one⟩ := run_for X86_64.discv5_action.equal left first
    obtain ⟨two⟩ := run_for X86_64.discv5_action.equal right second
    have pub := run_public X86_64.discv5_action.equal left right same one two
    refine ⟨pub.1, pub.2, ?_⟩
    rw [observed (run_result left one), observed (run_result right two), advertised]
  timing := by
    intro wrapper action g h e f s u t v trace other left right same first second
    obtain ⟨one⟩ := run_for X86_64.discv5_action.equal left first
    obtain ⟨two⟩ := run_for X86_64.discv5_action.equal right second
    rw [(run_public X86_64.discv5_action.equal left right same one two).1]
  effects := by
    intro g extent s t trace entry completed
    obtain ⟨run⟩ := run_for X86_64.discv5_action.equal entry completed
    exact run.system

end X86_64.discv5_wakeup
