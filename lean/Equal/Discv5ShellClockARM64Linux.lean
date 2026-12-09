import Requirements.Discv5ShellClockARM64Linux
import Proofs.Discv5ShellClockARM64LinuxProgress
import Equal.Discv5ShellNowARM64Linux

namespace ARM64.Linux.discv5_shell_clock

open Arm64 Discv5.Baseline Discv5.ShellClock.ARM64.Linux

private def child := ARM64.Linux.discv5_shell_now.equal

theorem equal : Equal requirements where
  reference := by
    intro c r s t trace entry run
    exact (reference_all child entry c r run).1
  abi := by
    intro c r s t trace entry run
    obtain ⟨pc, sp, restored⟩ := universal_restored child entry c r run
    exact ⟨pc, sp, restored, universal_extra child entry c r run, universal_vregs child entry c r run⟩
  memorySafety := by
    intro c r s t trace entry run
    exact ⟨caller_access_granted child entry c r run, child_access_witness child entry c r run, universal_frame child entry c r run, entropy_lease s entry r⟩
  termination := by
    intro c r s entry
    obtain ⟨t, trace, run, bound, unique⟩ := termination child entry c r
    refine ⟨t, trace, run, bound, unique, ?_, ?_⟩
    · intro mid front segment
      obtain ⟨rest, suffix⟩ := before_extend entry r segment
      exact ⟨before_prefix_bound entry r segment, childEntry s, rest, suffix, child_pc s, child_link s⟩
    · intro a pre before pc
      obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
      constructor
      · intro mid events segment
        have bound := child_prefix_bound child entry c (by simpa only [child_pc] using segment)
        obtain ⟨last, full, complete, _, _⟩ := child.termination c (childEntry s) (checked_child_entry entry)
        have actual := complete
        rw [Discv5.ShellNow.ARM64.Linux.continuation, child_link] at actual
        obtain ⟨tail, _, result⟩ := child_extend segment actual
        exact ⟨bound, last, tail, result⟩
      · intro returned events done mid front segment
        have actual := done
        rw [child_pc] at actual
        exact ⟨after_prefix_bound child entry c r actual segment, after_extend child entry c r actual segment⟩
  concurrency := by
    intro c r s t trace entry run a b peer
    exact peer_outcome child entry c r run peer b
  publicTrace := by
    intro c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_trace child leftEntry rightEntry same left right
  disclosure := by
    intro c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_status child leftEntry rightEntry same left right
  timing := by
    intro cost childCost mul div c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_timing child leftEntry rightEntry same left right cost childCost mul div
  effects := by
    intro c r s t trace entry run
    exact ⟨universal_ambient child entry c r run, exact_random_events child entry c r run⟩

end ARM64.Linux.discv5_shell_clock
