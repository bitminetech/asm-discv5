import Proofs.Discv5ShellClockX86_64LinuxFinal

namespace X86_64.Linux.discv5_shell_clock
open X86 Discv5.Baseline Discv5.ShellClock.X86_64.Linux
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem equal : Equal requirements where
  reference := by
    intro g c r s t trace entry run
    exact result_proof entry c r run
  abi := by
    intro g c r s t trace entry run
    have stack := (completed_status entry c r run).2
    have saved := saved_proof entry c r run
    have ambient := completed_ambient entry c r run
    cases run with
    | returned before pc called after stop => exact ⟨stop, stack, saved, ambient⟩
  memorySafety := by
    intro g c r s t trace entry run
    refine ⟨caller_granted entry c r run, ?_, (completed_frame entry c r run).1,
      (fun _ _ segment => before_prefix_granted entry c r run segment), ?_⟩
    · have grants := child_granted entry c r run
      cases run with
      | returned before pc called after stop =>
        obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
        exact ⟨childEntry s, before, pc, grants⟩
    · intro a pre before pc
      obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
      constructor
      · intro mid front segment
        exact child_prefix_granted entry c segment
      · intro child events done mid front segment
        exact after_prefix_granted entry c r run done segment
  termination := by
    intro g c r s entry
    obtain ⟨t, trace, run⟩ := completed_exists entry c r
    refine ⟨t, trace, run, completed_bound entry c r run, ?_, ?_, ?_⟩
    · intro u other done
      exact run.unique entry done
    · intro mid front segment
      obtain ⟨rest, tail⟩ := before_extend entry r segment
      exact ⟨before_bound entry r segment, childEntry s, rest, tail, child_pc s⟩
    · intro a pre before pc
      obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
      constructor
      · intro mid front segment
        obtain ⟨last, rest, tail, stop⟩ := child_extend entry c segment
        obtain ⟨_, _, _, _, _, bounds⟩ := X86_64.Linux.discv5_shell_now.equal.termination g c (childEntry s) (child_entry entry)
        exact ⟨bounds mid front segment, last, rest, tail, stop⟩
      · intro child events done mid front segment
        exact ⟨after_prefix_bound entry c r done segment, after_extend entry c r done segment⟩
  concurrency := by
    intro g c r s t trace entry run a b peer
    obtain ⟨after, done, status, frame⟩ := peer_concurrency entry c r run peer b
    have valid := patch_entry entry peer b
    have saved1 := saved_proof entry c r run
    have saved2 := saved_proof valid c r done
    have ambient1 := completed_ambient entry c r run
    have ambient2 := completed_ambient valid c r done
    have result := result_proof valid c r done
    refine ⟨after, done, status, ?_, ?_, ?_, frame⟩
    · intro reg member
      exact (saved2 reg member).trans (saved1 reg member).symm
    · exact ⟨ambient2.1.trans ambient1.1.symm, ambient2.2.1.trans ambient1.2.1.symm,
        ambient2.2.2.1.trans ambient1.2.2.1.symm, ambient2.2.2.2.1.trans ambient1.2.2.2.1.symm,
        ambient2.2.2.2.2.1.trans ambient1.2.2.2.2.1.symm, ambient2.2.2.2.2.2.trans ambient1.2.2.2.2.2.symm⟩
    · exact result
  publicTrace := by
    intro g h c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_trace leftEntry rightEntry same left right
  disclosure := by
    intro g h c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_status leftEntry rightEntry same left right
  timing := by
    intro cost childCost mul div g h c d r q s u t v trace other leftEntry rightEntry same left right
    have traces := public_trace leftEntry rightEntry same left right
    have clocks := same.clock
    subst d
    subst other
    rfl
  effects := by
    intro g c r s t trace entry run
    exact ⟨completed_ambient entry c r run, completed_random_events entry c r run⟩
end X86_64.Linux.discv5_shell_clock
