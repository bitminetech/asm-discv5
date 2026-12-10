import Proofs.Discv5ShellCloseLinuxRISCV64Run

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ShellClose.Linux (Completion)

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

theorem Replay.prefix {c : Completion} {base stop : Address}
    {s final mid : Machine} {full pre : List Observation}
    (run : Replay c base stop s full final) (returned : final.regs.get? .PC = some stop)
    (initial : Replay c base stop s pre mid) :
    ∃ tail, full = pre ++ tail ∧ Replay c base stop mid tail final := by
  induction run generalizing mid pre with
  | done s =>
    cases initial with
    | done => exact ⟨[], rfl, .done _⟩
    | next i _ atPC inside =>
      exact (inside (by simp only [pc, returned, Option.getD_some])).elim
    | close atPC inside =>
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
      exact ⟨rest, congrArg (observe base i _ :: ·) eq, remaining⟩
    | close pcJ =>
      exact (io (same_slot (Option.some.inj (pcI.symm.trans pcJ)))).elim
  | close pcI inI fetI decI trapI number _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .close pcI inI fetI decI trapI number (by assumption)⟩
    | next j jo pcJ =>
      exact (jo (same_slot (Option.some.inj (pcJ.symm.trans pcI)))).elim
    | close pcJ inJ fetJ decJ trapJ numberJ tailJ =>
      rw [trapI] at trapJ
      cases trapJ
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (observe base 6 _ :: ·) eq, remaining⟩

theorem Replay.unique {c : Completion} {base stop : Address}
    {s t u : Machine} {left right : List Observation}
    (a : Replay c base stop s left t) (b : Replay c base stop s right u)
    (atT : t.regs.get? .PC = some stop) (atU : u.regs.get? .PC = some stop) :
    t = u ∧ left = right := by
  obtain ⟨tail, eq, remainder⟩ := a.prefix atT b
  cases remainder with
  | done => exact ⟨rfl, by simpa using eq⟩
  | next i _ here inside => exact (inside (by simp only [pc, atU, Option.getD_some])).elim
  | close here inside => exact (inside (by simp only [pc, atU, Option.getD_some])).elim

end Discv5.ShellClose.LinuxRISCV64
