import Proofs.Discv5ShellNowLinuxRISCV64Contract

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

private theorem offsetsDistinct :
    ∀ i j : Slot, (siteAt i).offset = (siteAt j).offset → i = j := by decide +kernel

theorem same_slot {base : Address} {i j : Slot} (eq : sitePC base i = sitePC base j) : i = j := by
  apply offsetsDistinct
  unfold sitePC at eq
  have sub := (BitVec.add_right_inj base).mp eq
  have nat := congrArg BitVec.toNat sub
  have li : (siteAt i).offset < 2^64 := by have := site_offset i; omega
  have lj : (siteAt j).offset < 2^64 := by have := site_offset j; omega
  simpa [Nat.mod_eq_of_lt li, Nat.mod_eq_of_lt lj] using nat

theorem Replay.prefix {place : Placement} {c : ClockCompletion} {base stack stop : Address}
    {s final mid : Machine} {full pre : List Observation}
    (run : Replay place c base stack stop s full final) (returned : final.regs.get? .PC = some stop)
    (initial : Replay place c base stack stop s pre mid) :
    ∃ tail, full = pre ++ tail ∧ Replay place c base stack stop mid tail final := by
  induction run generalizing mid pre with
  | done s =>
    cases initial with
    | done => exact ⟨[], rfl, .done _⟩
    | next i _ atPC inside =>
      exact (inside (by simp only [pc, returned, Option.getD_some])).elim
    | clock atPC inside =>
      exact (inside (by simp only [pc, returned, Option.getD_some])).elim
  | next i io pcI inI fetI decI retI _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .next i io pcI inI fetI decI retI (by assumption)⟩
    | next j jo pcJ inJ fetJ decJ retJ tailJ =>
      have aligned : i = j := same_slot (Option.some.inj (pcI.symm.trans pcJ))
      subst j
      rw [retI] at retJ
      cases retJ
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (ordinaryObservation base i _ :: ·) eq, remaining⟩
    | clock pcJ =>
      exact (io (same_slot (Option.some.inj (pcI.symm.trans pcJ)))).elim
  | clock pcI inI fetI decI trapI number clock buffer _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .clock pcI inI fetI decI trapI number clock buffer (by assumption)⟩
    | next j jo pcJ =>
      exact (jo (same_slot (Option.some.inj (pcJ.symm.trans pcI)))).elim
    | clock pcJ inJ fetJ decJ trapJ numberJ clockJ bufferJ tailJ =>
      rw [trapI] at trapJ
      cases trapJ
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (clockObservation base ⟨113, 1, (timespec stack).base⟩ c :: ·) eq, remaining⟩

theorem Replay.unique {place : Placement} {c : ClockCompletion} {base stack stop : Address}
    {s t u : Machine} {left right : List Observation}
    (a : Replay place c base stack stop s left t) (b : Replay place c base stack stop s right u)
    (atT : t.regs.get? .PC = some stop) (atU : u.regs.get? .PC = some stop) :
    t = u ∧ left = right := by
  obtain ⟨tail, eq, remainder⟩ := a.prefix atT b
  cases remainder with
  | done => exact ⟨rfl, by simpa using eq⟩
  | next i _ here inside => exact (inside (by simp only [pc, atU, Option.getD_some])).elim
  | clock here inside => exact (inside (by simp only [pc, atU, Option.getD_some])).elim

theorem exact_completed {place : Placement} {c : ClockCompletion} {s t : Machine} {events : List Observation}
    (entry : Entry place s) (done : finished place c s t events) :
    VerifiedRun place c s t ∧ events = programTrace (pc s) (sp s) c := by
  obtain ⟨canonical, verified⟩ := run_verified entry c
  obtain ⟨same, trace⟩ := done.1.unique verified.finished.1 done.2 verified.finished.2
  exact ⟨same ▸ verified, trace⟩

end Discv5.ShellNow.LinuxRISCV64
