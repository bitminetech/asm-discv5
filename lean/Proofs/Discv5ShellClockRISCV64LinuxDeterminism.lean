import Proofs.Discv5ShellClockRISCV64LinuxSteps
import Proofs.Discv5ShellNowLinuxRISCV64Determinism

namespace Discv5.ShellClock.RISCV64.Linux

open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

private theorem offsetsDistinct : ∀ i j : Slot, (siteAt i).offset = (siteAt j).offset → i = j := by
  decide +kernel

theorem matchingSlot {base : Address} {i j : Slot} (same : sitePC base i = sitePC base j) :
    i = j := by
  apply offsetsDistinct
  unfold sitePC at same
  have nat := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have li : (siteAt i).offset < 2^64 := by have := site_offset i; omega
  have lj : (siteAt j).offset < 2^64 := by have := site_offset j; omega
  simpa [Nat.mod_eq_of_lt li, Nat.mod_eq_of_lt lj] using nat

theorem Replay.splitPrefix {p : Placement} {clock : ClockCompletion} {random : RandomReply}
    {base out stop : Address} {s t m : Machine} {trace front : List Observation}
    (whole : Replay p clock random base out stop s trace t) (returned : t.regs.get? .PC = some stop)
    (prefixRun : Replay p clock random base out stop s front m) :
    ∃ tail, trace = front ++ tail ∧ Replay p clock random base out stop m tail t := by
  induction whole generalizing m front with
  | done =>
    cases prefixRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ _ _ running | nested _ running | random _ running =>
      exact (running (by simp [pc, returned])).elim
  | next i other here running fetched decoded retired rest ih =>
    cases prefixRun with
    | done => exact ⟨_, rfl, .next i other here running fetched decoded retired rest⟩
    | next j _ h _ _ _ r more =>
      have eq := matchingSlot (Option.some.inj (here.symm.trans h))
      subst j
      rw [retired] at r
      cases r
      obtain ⟨left, eq, run⟩ := ih returned more
      exact ⟨left, congrArg (_ :: ·) eq, run⟩
    | nested h => exact (other.1 (matchingSlot (Option.some.inj (here.symm.trans h)))).elim
    | random h => exact (other.2 (matchingSlot (Option.some.inj (here.symm.trans h)))).elim
  | nested here running fetched decoded retired target resume child rest ih =>
    cases prefixRun with
    | done => exact ⟨_, rfl, .nested here running fetched decoded retired target resume child rest⟩
    | next j other h => exact (other.1 (matchingSlot (Option.some.inj (h.symm.trans here)))).elim
    | random h =>
      have eq : nestedSlot = syscallSlot := matchingSlot (Option.some.inj (here.symm.trans h))
      exact (by decide : nestedSlot ≠ syscallSlot) eq |>.elim
    | nested _ _ _ _ linked _ _ child' more =>
      rw [retired] at linked
      cases linked
      obtain ⟨same, calls⟩ :=
        Discv5.ShellNow.LinuxRISCV64.Replay.unique child.1 child'.1 child.2 child'.2
      cases same
      cases calls
      obtain ⟨left, eq, run⟩ := ih returned more
      refine ⟨left, ?_, run⟩
      simp only [List.cons_append, List.append_assoc, ← eq]
  | random here running fetched decoded trapped number pointer length flags rest ih =>
    cases prefixRun with
    | done => exact ⟨_, rfl, .random here running fetched decoded trapped number pointer length flags rest⟩
    | next j other h => exact (other.2 (matchingSlot (Option.some.inj (h.symm.trans here)))).elim
    | nested h =>
      have eq : nestedSlot = syscallSlot := matchingSlot (Option.some.inj (h.symm.trans here))
      exact (by decide : nestedSlot ≠ syscallSlot) eq |>.elim
    | random _ _ _ _ trap _ _ _ _ more =>
      rw [trapped] at trap
      cases trap
      obtain ⟨left, eq, run⟩ := ih returned more
      exact ⟨left, congrArg (_ :: ·) eq, run⟩

theorem finished_unique {p : Placement} {clock : ClockCompletion} {random : RandomReply}
    {s t u : Machine} {trace other : List Observation}
    (a : Finished p clock random s t trace) (b : Finished p clock random s u other) :
    t = u ∧ trace = other := by
  obtain ⟨left, eq, remaining⟩ := a.1.splitPrefix a.2 b.1
  cases remaining with
  | done => exact ⟨rfl, by simpa using eq⟩
  | next _ _ _ running | nested _ running | random _ running =>
    exact (running (by simp [pc, b.2])).elim

end Discv5.ShellClock.RISCV64.Linux
