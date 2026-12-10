import Proofs.Discv5ShellCloseLinuxRISCV64Determinism

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

private theorem Replay.same_step {c : Completion} {base stop : Address} {s t u : Machine}
    {e f : Observation} (left : Replay c base stop s [e] t) (right : Replay c base stop s [f] u) :
    t = u ∧ e = f := by
  cases left with
  | next i noTrap here live fetched decoded retired next =>
    cases next
    cases right with
    | next j noTrapJ hereJ liveJ fetchedJ decodedJ retiredJ nextJ =>
      have same := same_slot (Option.some.inj (here.symm.trans hereJ))
      subst j
      cases nextJ
      rw [retired] at retiredJ
      cases retiredJ
      exact ⟨rfl, rfl⟩
    | close hereJ => exact (noTrap (same_slot (Option.some.inj (here.symm.trans hereJ)))).elim
  | close here live fetched decoded trapped number next =>
    cases next
    cases right with
    | next j noTrap hereJ => exact (noTrap (same_slot (Option.some.inj (hereJ.symm.trans here)))).elim
    | close hereJ liveJ fetchedJ decodedJ trappedJ numberJ nextJ =>
      cases nextJ
      rw [trapped] at trappedJ
      cases trappedJ
      exact ⟨rfl, rfl⟩

theorem Tracked.cut {place : Placement} {initial s mid t : Machine} {c : Completion}
    {full before : List Observation} (all : Tracked place initial c s full t)
    (stop : t.regs.get? .PC = some (link initial))
    (leading : Replay c (pc initial) (link initial) s before mid) :
    ∃ after, full = before ++ after ∧
      Tracked place initial c s before mid ∧ Tracked place initial c mid after t := by
  induction all generalizing mid before with
  | done s =>
    cases leading with
    | done => exact ⟨[], rfl, .done _, .done _⟩
    | next i noTrap here live => exact (live (by simp only [pc, stop, Option.getD_some])).elim
    | close here live => exact (live (by simp only [pc, stop, Option.getD_some])).elim
  | next actual patched remaining ih =>
    cases leading with
    | done => exact ⟨_, rfl, .done _, .next actual patched remaining⟩
    | next i ordinary here live fetched decoded retired rest =>
      obtain ⟨rfl, rfl⟩ := actual.same_step (.next i ordinary here live fetched decoded retired (.done _))
      obtain ⟨after, ordered, prefixRun, suffixRun⟩ := ih stop rest
      exact ⟨after, congrArg (_ :: ·) ordered, .next actual patched prefixRun, suffixRun⟩
    | close here live fetched decoded trapped number rest =>
      obtain ⟨rfl, rfl⟩ := actual.same_step (.close here live fetched decoded trapped number (.done _))
      obtain ⟨after, ordered, prefixRun, suffixRun⟩ := ih stop rest
      exact ⟨after, congrArg (_ :: ·) ordered, .next actual patched prefixRun, suffixRun⟩

end Discv5.ShellClose.LinuxRISCV64
