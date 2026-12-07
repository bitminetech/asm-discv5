import Proofs.Discv5ShellClockRISCV64LinuxChecked
import Proofs.Discv5ShellClockRISCV64LinuxConcurrency
import Proofs.Discv5ShellClockRISCV64LinuxPermissions
import Proofs.Discv5ShellClockRISCV64LinuxPublic

namespace RISCV64.Linux.discv5_shell_clock

open Discv5.ShellClock.RISCV64.Linux Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

private theorem canonical {p : Placement} {c : ClockCompletion} {r : RandomReply} {s t : Machine}
    {trace : List Observation} (entry : Entry p s) (completed : Finished p c r s t trace) :
    trace = programTrace s c r ∧ Kept s t ∧ Restored s t ∧ FramePreserved p s s t ∧
      (∀ event ∈ Discv5.ShellNow.LinuxRISCV64.programTrace (nestedBase (pc s)) (frame (sp s)).base c,
        Granted p s (.nested event)) ∧
      t.regs.get? .x10 = some (resultStatus (Discv5.ShellNow.reference c.reply) r) := by
  obtain ⟨other, events, run, _, schedule, kept, abi, memory, grants, _, status⟩ :=
    run_composed RISCV64.Linux.discv5_shell_now.equal entry c r
  obtain ⟨same, eventEq⟩ := finished_unique completed run
  subst other
  exact ⟨eventEq.trans schedule, kept, abi, memory, grants, status⟩

theorem equal : Equal requirements where
  reference := by
    intro p c r s t trace entry completed
    obtain ⟨other, steps, run, _, _, _, _, _, value⟩ := native_correct entry c r
    obtain ⟨same, _⟩ := finished_unique completed run
    exact same.symm ▸ value
  abi := by
    intro p c r s t trace entry completed
    obtain ⟨_, kept, abi, _, _, _⟩ := canonical entry completed
    exact ⟨kept, abi, completed.2⟩
  memorySafety := by
    intro p c r s t trace entry completed
    obtain ⟨schedule, _, _, outside, child, _⟩ := canonical entry completed
    exact ⟨fun event seen => scheduledGranted entry c r child (schedule ▸ seen), outside⟩
  termination := by
    intro p c r s entry
    obtain ⟨t, trace, run, bounded, unique, _, _, _, _⟩ := native_correct entry c r
    refine ⟨t, trace, run, bounded, unique, ?_⟩
    intro mid front prefixRun
    obtain ⟨tail, eq, _⟩ := run.1.splitPrefix run.2 prefixRun
    rw [eq, List.length_append] at bounded
    omega
  concurrency := by
    intro p c r s t trace entry completed a b peer
    exact peer_outcome RISCV64.Linux.discv5_shell_now.equal entry completed peer b
  publicTrace := by
    intro p q c d r e a b af bf ta tb entryA entryB pub runA runB
    exact (canonical entryA runA).1.trans ((public_program pub).trans (canonical entryB runB).1.symm)
  disclosure := by
    intro p q c d r e a b af bf ta tb entryA entryB pub runA runB
    obtain ⟨_, _, _, _, _, statusA⟩ := canonical entryA runA
    obtain ⟨_, _, _, _, _, statusB⟩ := canonical entryB runB
    rw [statusA, statusB, public_return pub]
  timing := by
    intro cost mul div p q c d r e a b af bf ta tb entryA entryB pub runA runB
    have same := (canonical entryA runA).1.trans ((public_program pub).trans (canonical entryB runB).1.symm)
    simp only [modeledCost, same, pub.clock]
  effects := by
    intro p c r s t trace entry completed
    obtain ⟨schedule, kept, _, _, _, _⟩ := canonical entry completed
    obtain ⟨direct, os⟩ := program_calls s c r
    exact ⟨schedule ▸ direct, schedule ▸ os, kept.output, kept.tags⟩

end RISCV64.Linux.discv5_shell_clock
